-- Prove2me | solution 1 for SymBreakQGT.lemma_J_47
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:09:36.885787+00:00
-- url     : https://prove2.me/submissions/89f5950f-720d-48ab-9901-73cd997cb913

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_85.hex_52.Def_SymBreakQGT_FockTools

open Matrix Filter Asymptotics SymBreakQGT
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

noncomputable section
namespace CoherentTail
variable {M : Type} [Fintype M]

lemma expo (a : M → ℝ) (ha : ∀ i, 0 ≤ a i) :
    HasSum (fun y : M → ℕ => ∏ j, (a j) ^ (y j) / (y j).factorial) (Real.exp (∑ j, a j)) := by
  classical
  let S := fun n => Fintype.piFinset (fun _ : M => Finset.range n)
  let F := fun y : M → ℕ => ∏ j, (a j) ^ (y j) / (y j).factorial
  have ht : Tendsto S atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro n m h y hy
      exact Fintype.mem_piFinset.mpr fun i => Finset.range_mono h (Fintype.mem_piFinset.mp hy i)
    · intro y
      exact ⟨Finset.univ.sup y + 1, Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := y) (Finset.mem_univ i)))⟩
  have hlim : Tendsto (fun n => ∑ y ∈ S n, F y) atTop (𝓝 (Real.exp (∑ j, a j))) := by
    have he (n : ℕ) : (∑ y ∈ S n, F y) =
        ∏ j, ∑ m ∈ Finset.range n, a j ^ m / (m.factorial : ℝ) :=
      (Finset.prod_univ_sum (κ := fun _ : M => ℕ) (fun _ => Finset.range n)
        (fun j m => a j ^ m / (m.factorial : ℝ))).symm
    rw [Real.exp_sum]
    simp only [he, Real.exp_eq_exp_ℝ]
    exact tendsto_finsetProd _ fun j _ => (NormedSpace.expSeries_div_hasSum_exp (a j)).tendsto_sum_nat
  have hpos (y : M → ℕ) : 0 ≤ F y :=
    Finset.prod_nonneg fun j _ => div_nonneg (pow_nonneg (ha j) _) (Nat.cast_nonneg _)
  have hs : Summable F := by
    apply summable_of_sum_le (c := Real.exp (∑ j, a j)) hpos
    intro s
    apply ge_of_tendsto hlim
    filter_upwards [ht.eventually (eventually_ge_atTop s)] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg hn (fun y _ _ => hpos y)
  exact hasSum_of_subseq_of_summable hs.norm ht hlim

lemma moment (x : M → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun y : M → ℕ => r ^ numTot y * ‖coherentVec x y‖ ^ 2)
      (Real.exp ((r - 1) * ∑ j, ‖x j‖ ^ 2)) := by
  have h := (expo (fun i => r * ‖x i‖ ^ 2) (fun i => by positivity)).mul_left
    (Real.exp (-(∑ j, ‖x j‖ ^ 2)))
  rw [← Real.exp_add, ← Finset.mul_sum, show -(∑ j, ‖x j‖ ^ 2) + r * (∑ j, ‖x j‖ ^ 2) =
    (r - 1) * ∑ j, ‖x j‖ ^ 2 by ring] at h
  refine h.congr_fun fun y => ?_
  rw [coherentVec, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.exp_pos _).le, sq (Real.exp _),
    ← Real.exp_add, add_halves, norm_prod, ← Finset.prod_pow, numTot, ← Finset.prod_pow_eq_pow_sum,
    mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_pow, div_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, pow_right_comm, mul_div_assoc]

end CoherentTail
namespace CoherentTail
variable {M : Type} [Fintype M]

lemma scale {η β α : ℝ} (hs : ScaleConditions η β α) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ cutN η n ∧
      3 * (3 * (n : ℝ) ^ betaBar β η) ^ 2 ≤ cutN η n * Real.log 2 := by
  have hy : 0 < η := hs.1
  have hb : 2 * betaBar β η < η := by unfold betaBar; linarith [hs.2.2.2.1]
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * betaBar β η - η)) atTop (𝓝 0) := by
    rw [show 2 * betaBar β η - η = -(η - 2 * betaBar β η) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (n : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 216 by norm_num)),
    hu.eventually (eventually_ge_atTop 4), eventually_gt_atTop 0] with n hn he hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hf : (n : ℝ) ^ η < (cutL η n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : cutL η n ≤ 2 * cutN η n + 1 := by unfold cutN; omega
  have hc : (n : ℝ)^η ≤ 4 * cutN η n := by
    have hdiv' : (cutL η n : ℝ) ≤ 2 * cutN η n + 1 := by exact_mod_cast hdiv
    linarith
  constructor
  · exact_mod_cast (show (1 : ℝ) ≤ cutN η n by linarith)
  · rw [Real.rpow_sub hp, div_lt_iff₀ (by positivity), mul_comm (2 : ℝ),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hp.le] at hn
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (cutN η n))]

lemma tail (x : M → ℂ) (m : ℕ) (hm : 3 * (∑ j, ‖x j‖ ^ 2) ≤ m * Real.log 2)
    (f : (M → ℕ) → ℝ) (hf : ∀ y, f y ≤ ‖coherentVec x y‖ ^ 2)
    (hs : ∀ y, numTot y < m → f y = 0) (hsm : Summable f) :
    ∑' y, f y ≤ (2 : ℝ)^(-(m : ℝ)) := by
  have hlim := moment x 4 (by norm_num)
  have hle (y : M → ℕ) : (4 : ℝ)^m * f y ≤ 4 ^ numTot y * ‖coherentVec x y‖ ^ 2 := by
    rcases lt_or_ge (numTot y) m with h|h
    · rw [hs y h, mul_zero]
      positivity
    · exact (mul_le_mul_of_nonneg_left (hf y) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (sq_nonneg _))
  have hb := (hsm.mul_left ((4 : ℝ)^m)).tsum_le_tsum hle hlim.summable
  rw [hsm.tsum_mul_left, hlim.tsum_eq, show (4 : ℝ) - 1 = 3 by norm_num] at hb
  have hc := (Real.exp_le_exp.mpr hm)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hc
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
  have hd := hb.trans hc
  rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow, mul_assoc] at hd
  exact (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ)^m by positivity)).mp (by
    rwa [mul_one, mul_comm (∑' y, f y)])

lemma estimates (x : M → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (he : 3 * (∑ j, ‖x j‖ ^ 2) ≤ N * Real.log 2) :
    let t : ℝ := ∑' y, if numTot y ≤ N then ‖coherentVec x y‖ ^ 2 else 0
    1 - t ≤ (2 : ℝ) ^ (-(N : ℝ)) ∧
      (∀ m : ℕ, N ≤ m →
        fockNorm (fun y => if numTot y = m then coherentVec x y else 0) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) ∧
        (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ (2 : ℝ) ^ (-(N : ℝ) / 2)) ∧
      1 / 2 ≤ t := by
  have hsum : HasSum (fun y => ‖coherentVec x y‖ ^ 2) 1 := by
    simpa using moment x 1 (by norm_num)
  intro t
  have hs : Summable (fun y => if numTot y ≤ N then ‖coherentVec x y‖ ^ 2 else 0) :=
    by exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun _ => by split <;> simp) hsum.summable
  have ht : 1 - t ≤ (2 : ℝ)^(-(N : ℝ)) := by
    have h := tail x N he (fun y => ‖coherentVec x y‖ ^ 2 -
        if numTot y ≤ N then ‖coherentVec x y‖ ^ 2 else 0)
      (fun y => sub_le_self _ (by split <;> positivity))
      (fun y hy => by rw [if_pos hy.le, sub_self]) (hsum.summable.sub hs)
    rwa [hsum.summable.tsum_sub hs, hsum.tsum_eq] at h
  refine ⟨ht, ?_, ?_⟩
  · intro m hm
    have he' := he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
    refine ⟨?_, Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)⟩
    rw [fockNorm, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← Real.rpow_mul_natCast (by norm_num)]
    simp only [apply_ite norm, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact tail x m he' _ (fun y => by split <;> simp)
      (fun y hy => if_neg hy.ne) (by exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun _ => by split <;> simp) hsum.summable)
  · have hp : (2 : ℝ)^(-(N : ℝ)) ≤ (2 : ℝ)^(-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hN)
    rw [Real.rpow_neg (by norm_num) 1, Real.rpow_one] at hp
    linarith

end CoherentTail
end

open Matrix SymBreakQGT
noncomputable section
namespace FockCut
variable {M : Type} [Fintype M] [DecidableEq M]

def up (s : M → ℕ) (j : M) := Function.update s j (s j + 1)

def down (s : M → ℕ) (j : M) := Function.update s j (s j - 1)

omit [Fintype M] in
lemma down_up (s : M → ℕ) (j : M) : down (up s j) j = s := by
  simp [up, down, Function.update_idem]

omit [Fintype M] in
lemma up_down (s : M → ℕ) (j : M) (h : 1 ≤ s j) : up (down s j) j = s := by
  simp [up, down, Function.update_idem, Nat.sub_add_cancel h]

lemma num_up (s : M → ℕ) (j : M) : numTot (up s j) = numTot s + 1 := by
  have h := Finset.sum_update_of_mem (Finset.mem_univ j) s (s j)
  rw [Function.update_eq_self] at h
  rw [numTot, up, Finset.sum_update_of_mem (Finset.mem_univ j), numTot, h]
  omega

omit [Fintype M] in
lemma up_iff (y s : M → ℕ) (j : M) :
    y = up s j ↔ 1 ≤ y j ∧ s = down y j := by
  constructor
  · rintro rfl
    simp [down_up, show up s j j = s j + 1 from Function.update_self ..]
  · rintro ⟨h, rfl⟩
    exact (up_down y j h).symm

lemma cre_zero (x : M → ℂ) (y s : M → ℕ) (h : numTot y ≠ numTot s + 1) :
    creationOp x y s = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (fun h' : y = up s j => h (h' ▸ num_up s j))

lemma ann_zero (x : M → ℂ) (y s : M → ℕ) (h : numTot s ≠ numTot y + 1) :
    annihilationOp x y s = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  refine if_neg (fun h' => h ?_)
  rw [(up_iff s y j).mpr h', num_up]

omit [DecidableEq M] in
lemma right_diag (A : Matrix (M → ℕ) (M → ℕ) ℂ) (f : (M → ℕ) → ℂ) (y s : M → ℕ) :
    arrMul A (diagonal f) y s = A y s * f s := by
  simp only [arrMul, of_apply]
  rw [tsum_eq_single s, diagonal_apply_eq]
  exact fun z hz => by rw [diagonal_apply_ne _ hz, mul_zero]

omit [DecidableEq M] in
lemma left_diag (A : Matrix (M → ℕ) (M → ℕ) ℂ) (f : (M → ℕ) → ℂ) (y s : M → ℕ) :
    arrMul (diagonal f) A y s = f y * A y s := by
  simp only [arrMul, of_apply]
  rw [tsum_eq_single y, diagonal_apply_eq]
  exact fun z hz => by rw [diagonal_apply_ne _ hz.symm, zero_mul]

/-- Each ladder crosses the cutoff in exactly one direction. -/
theorem comm (N : ℕ) (x : M → ℂ) :
    arrMul (bOp x) (projLe N) - arrMul (projLe N) (bOp x) =
      arrMul (creationOp x) (projEq N) + arrMul (annihilationOp x) (projEq (N + 1)) := by
  ext y s
  simp only [Matrix.sub_apply, Matrix.add_apply, projLe, projEq, right_diag, left_diag, bOp]
  by_cases hc : numTot y = numTot s + 1
  · rw [ann_zero x y s (by omega)]
    split_ifs <;> first | omega | ring
  rw [cre_zero x y s hc]
  by_cases ha : numTot s = numTot y + 1
  · split_ifs <;> first | omega | ring
  rw [ann_zero x y s ha]
  ring

def sector (M : Type) [Fintype M] [DecidableEq M] (N : ℕ) : Finset (M → ℕ) :=
  (Fintype.piFinset fun _ : M => Finset.range (N + 1)).filter fun s => numTot s = N

lemma mem_sector (s : M → ℕ) (N : ℕ) : s ∈ sector M N ↔ numTot s = N := by
  rw [sector, Finset.mem_filter, and_iff_right_iff_imp]
  intro hs
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
  rw [← hs]
  exact Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma has_sector {E : Type} [AddCommMonoid E] [TopologicalSpace E]
    (N : ℕ) (f : (M → ℕ) → E) :
    HasSum (fun s => if numTot s = N then f s else 0) (∑ s ∈ sector M N, f s) := by
  have h := hasSum_sum_of_ne_finset_zero (s := sector M N) (L := SummationFilter.unconditional _)
    (f := fun s => if numTot s = N then f s else (0 : E))
    (fun s hs => if_neg (mt (mem_sector s N).mpr hs))
  have he : (∑ s ∈ sector M N, if numTot s = N then f s else 0) =
      ∑ s ∈ sector M N, f s :=
    Finset.sum_congr rfl fun s hs => if_pos ((mem_sector s N).mp hs)
  rwa [he] at h

/-- Raising mode j identifies the lower sector with the upper states occupied at j. -/
lemma shift (N : ℕ) (j : M) (f : (M → ℕ) → ℝ) :
    (∑ s ∈ sector M N, f (up s j)) =
      ∑ y ∈ sector M (N + 1), if 1 ≤ y j then f y else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => up s j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    rw [Finset.mem_filter, mem_sector, num_up, (mem_sector s N).mp hs]
    simp [up]
  · intro s _ t _ h
    simpa only [down_up] using congrArg (fun u => down u j) h
  · intro y hy
    rw [Finset.mem_filter, mem_sector] at hy
    refine ⟨down y j, ?_, up_down y j hy.2⟩
    rw [mem_sector]
    have h := num_up (down y j) j
    rw [up_down y j hy.2, hy.1] at h
    omega

def action (N : ℕ) (A : Matrix (M → ℕ) (M → ℕ) ℂ) (v : (M → ℕ) → ℂ) (y : M → ℕ) :=
  ∑ s ∈ sector M N, A y s * v s

lemma act_sum (N : ℕ) (A : Matrix (M → ℕ) (M → ℕ) ℂ) (v : (M → ℕ) → ℂ) (y : M → ℕ) :
    HasSum (fun s => arrMul A (projEq N) y s * v s) (action N A v y) := by
  refine (has_sector N (fun s => A y s * v s)).congr_fun fun s => ?_
  simp only [projEq, right_diag]
  split <;> simp

lemma split_action (N : ℕ) (x : M → ℂ) (v : (M → ℕ) → ℂ) (y : M → ℕ) :
    arrMulVec (arrMul (bOp x) (projLe N) - arrMul (projLe N) (bOp x)) v y =
      action N (creationOp x) v y + action (N + 1) (annihilationOp x) v y := by
  rw [comm]
  simp only [arrMulVec, Matrix.add_apply, add_mul]
  exact ((act_sum N (creationOp x) v y).add (act_sum (N + 1) (annihilationOp x) v y)).tsum_eq

/-- The two terms land in disjoint sectors, so their squared norms add. -/
lemma squares (N : ℕ) (x : M → ℂ) (v : (M → ℕ) → ℂ) :
    (∑' y, ‖arrMulVec (arrMul (bOp x) (projLe N) - arrMul (projLe N) (bOp x)) v y‖ ^ 2) =
      (∑ y ∈ sector M (N + 1), ‖action N (creationOp x) v y‖ ^ 2) +
      (∑ y ∈ sector M N, ‖action (N + 1) (annihilationOp x) v y‖ ^ 2) := by
  refine HasSum.tsum_eq (HasSum.congr_fun
    ((has_sector (N + 1) (fun y => ‖action N (creationOp x) v y‖ ^ 2)).add
      (has_sector N (fun y => ‖action (N + 1) (annihilationOp x) v y‖ ^ 2))) ?_)
  intro y
  rw [split_action]
  have hc (hy : numTot y ≠ N + 1) : action N (creationOp x) v y = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [cre_zero x y s (by rwa [(mem_sector s N).mp hs]), zero_mul]
  have ha (hy : numTot y ≠ N) : action (N + 1) (annihilationOp x) v y = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [ann_zero x y s (by rw [(mem_sector s _).mp hs]; omega), zero_mul]
  by_cases hy : numTot y = N
  · have h' : numTot y ≠ N + 1 := by omega
    simp [if_pos hy, hc h']
  by_cases h' : numTot y = N + 1
  · simp [if_pos h', ha hy]
  simp [hc h', ha hy]

lemma sector_bound (N : ℕ) (v : (M → ℕ) → ℂ) {b : ℝ}
    (h : fockNorm (fun y => if numTot y = N then v y else 0) ≤ b) :
    (∑ y ∈ sector M N, ‖v y‖ ^ 2) ≤ b ^ 2 := by
  rw [fockNorm, Real.sqrt_le_iff] at h
  simp only [apply_ite norm, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, (has_sector N (fun y => ‖v y‖ ^ 2)).tsum_eq] at h
  exact h.2

omit [DecidableEq M] in
lemma cs (f g : M → ℂ) :
    ‖∑ j, f j * g j‖ ^ 2 ≤ (∑ j, ‖f j‖ ^ 2) * ∑ j, ‖g j‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma cre_action (N : ℕ) (x : M → ℂ) (v : (M → ℕ) → ℂ)
    (y : M → ℕ) (hy : numTot y = N + 1) :
    action N (creationOp x) v y =
      ∑ j, (Real.sqrt (y j) : ℂ) * (x j * if 1 ≤ y j then v (down y j) else 0) := by
  simp only [action, creationOp, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : 1 ≤ y j
  · have hd := num_up (down y j) j
    rw [up_down y j hj, hy] at hd
    have hm : down y j ∈ sector M N := (mem_sector _ _).mpr (by omega)
    rw [Finset.sum_eq_single_of_mem _ hm]
    · erw [if_pos ((up_iff y _ j).mpr ⟨hj, rfl⟩), if_pos hj,
        show ((down y j j : ℝ) + 1) = (y j : ℝ) by
          exact_mod_cast (show down y j j + 1 = y j by simp [down, Nat.sub_add_cancel hj])]
      ring
    intro s _ hs
    erw [if_neg (fun h => hs ((up_iff y s j).mp h).2), zero_mul]
  rw [if_neg hj, mul_zero, mul_zero]
  refine Finset.sum_eq_zero fun s _ => ?_
  erw [if_neg (fun h => hj ((up_iff y s j).mp h).1), zero_mul]

lemma ann_action (N : ℕ) (x : M → ℂ) (v : (M → ℕ) → ℂ)
    (s : M → ℕ) (hs : numTot s = N) :
    action (N + 1) (annihilationOp x) v s =
      ∑ j, star (x j) * ((Real.sqrt (up s j j) : ℂ) * v (up s j)) := by
  simp only [action, annihilationOp, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : up s j ∈ sector M (N + 1) := (mem_sector _ _).mpr (by rw [num_up, hs])
  rw [Finset.sum_eq_single_of_mem _ hm]
  · erw [if_pos ((up_iff _ s j).mp rfl), mul_assoc]
  intro y _ hy
  erw [if_neg (fun h => hy ((up_iff y s j).mpr h)), zero_mul]

/-- For creation, use the square roots of the output counts as one Cauchy–Schwarz factor. -/
lemma cre_bound (N : ℕ) (x : M → ℂ) (v : (M → ℕ) → ℂ) :
    (∑ y ∈ sector M (N + 1), ‖action N (creationOp x) v y‖ ^ 2) ≤
      (N + 1 : ℝ) * (∑ j, ‖x j‖ ^ 2) * ∑ s ∈ sector M N, ‖v s‖ ^ 2 := by
  calc
    _ ≤ ∑ y ∈ sector M (N + 1), (N + 1 : ℝ) *
        ∑ j, ‖x j‖ ^ 2 * ‖if 1 ≤ y j then v (down y j) else 0‖ ^ 2 := by
      refine Finset.sum_le_sum fun y hy => ?_
      have he := (mem_sector y _).mp hy
      rw [cre_action N x v y he]
      refine (cs (fun j => (Real.sqrt (y j) : ℂ))
        (fun j => x j * if 1 ≤ y j then v (down y j) else 0)).trans ?_
      have hsum : (∑ j, (y j : ℝ)) = (N + 1 : ℝ) := by exact_mod_cast he
      simp only [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        hsum, norm_mul, mul_pow, le_refl]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simpa [down_up, apply_ite norm] using
        (shift N j (fun y => ‖v (down y j)‖ ^ 2)).symm

/-- For annihilation, put the mode amplitudes in one Cauchy–Schwarz factor. -/
lemma ann_bound (N : ℕ) (x : M → ℂ) (v : (M → ℕ) → ℂ) :
    (∑ s ∈ sector M N, ‖action (N + 1) (annihilationOp x) v s‖ ^ 2) ≤
      (N + 1 : ℝ) * (∑ j, ‖x j‖ ^ 2) * ∑ y ∈ sector M (N + 1), ‖v y‖ ^ 2 := by
  calc
    _ ≤ ∑ s ∈ sector M N, (∑ j, ‖x j‖ ^ 2) *
        ∑ j, (up s j j : ℝ) * ‖v (up s j)‖ ^ 2 := by
      refine Finset.sum_le_sum fun s hs => ?_
      rw [ann_action N x v s ((mem_sector s _).mp hs)]
      refine (cs (fun j => star (x j))
        (fun j => (Real.sqrt (up s j j) : ℂ) * v (up s j))).trans ?_
      simp only [norm_star, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), le_refl]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_comm ((N : ℝ) + 1), mul_assoc]
      congr 1
      have h (j : M) : (∑ s ∈ sector M N, (up s j j : ℝ) * ‖v (up s j)‖ ^ 2) =
          ∑ y ∈ sector M (N + 1), (y j : ℝ) * ‖v y‖ ^ 2 := by
        rw [shift N j (fun y => (y j : ℝ) * ‖v y‖ ^ 2)]
        refine Finset.sum_congr rfl fun y _ => ?_
        split
        · rfl
        · simp [show y j = 0 by omega]
      simp_rw [h]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast (mem_sector y _).mp hy

theorem estimate (N : ℕ) (x : M → ℂ) (v : (M → ℕ) → ℂ) {b : ℝ}
    (h0 : fockNorm (fun y => if numTot y = N then v y else 0) ≤ b)
    (h1 : fockNorm (fun y => if numTot y = N + 1 then v y else 0) ≤ b) :
    fockNorm (arrMulVec (arrMul (bOp x) (projLe N) - arrMul (projLe N) (bOp x)) v) ≤
      2 * Real.sqrt (N + 1) * Real.sqrt (∑ j, ‖x j‖ ^ 2) * b := by
  have hb : 0 ≤ b := (Real.sqrt_nonneg _).trans h0
  have hx : 0 ≤ ∑ j, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ (N + 1 : ℝ) * (∑ j, ‖x j‖ ^ 2) := by positivity
  rw [fockNorm, squares, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  refine (add_le_add ((cre_bound N x v).trans (mul_le_mul_of_nonneg_left (sector_bound N v h0) hp))
    ((ann_bound N x v).trans (mul_le_mul_of_nonneg_left (sector_bound (N + 1) v h1) hp))).trans ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx]
  linarith [mul_nonneg hp (sq_nonneg b)]

end FockCut
end

open Matrix Filter Asymptotics SymBreakQGT
namespace FockCut
lemma decay {η β α : ℝ} (hs : ScaleConditions η β α) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, a ≤ 3 * (n : ℝ) ^ betaBar β η →
      2 * Real.sqrt (cutN η n + 1) * a * (2 : ℝ)^(-(cutN η n : ℝ) / 2) ≤ deltaN α η n := by
  have he := hs.1
  have ht := (isLittleO_log_rpow_atTop he).bound (show (0 : ℝ) < 1 / 64 by norm_num)
  have hu : Tendsto (fun n : ℕ => (n : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, hu.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 12] with n hlog hl hn
  have hn' : 12 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
    abs_of_nonneg (Real.rpow_nonneg hn0.le η)] at hlog
  have hf : (n : ℝ) ^ η < (cutL η n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : cutL η n ≤ 2 * cutN η n + 1 := by unfold cutN; omega
  have hdiv' : (cutL η n : ℝ) ≤ 2 * cutN η n + 1 := by exact_mod_cast hdiv
  have hcut : (n : ℝ)^η ≤ 4 * cutN η n := by linarith
  have htail : (2 : ℝ)^(-(cutN η n : ℝ) / 2) ≤ (n : ℝ)^(-(4 : ℝ)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_rpow hn0]
    have hhalf : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (cutN η n))]
  have hpow {a : ℝ} (ha : a ≤ 1) : (n : ℝ)^a ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn1 ha).trans_eq (Real.rpow_one _)
  have hN : (cutN η n : ℝ) ≤ n :=
    (Nat.cast_le.mpr (show cutN η n ≤ cutL η n by unfold cutN; omega)).trans
      ((Nat.floor_le (by positivity : 0 ≤ (n : ℝ)^η)).trans (hpow (by linarith [hs.2.1])))
  have hsqrt : Real.sqrt (cutN η n + 1) ≤ n := by
    rw [Real.sqrt_le_iff]
    exact ⟨hn0.le, by nlinarith⟩
  intro a ha
  have ha' : a ≤ 3 * (n : ℝ) :=
    ha.trans (mul_le_mul_of_nonneg_left (hpow (by unfold betaBar; linarith [hs.2.1, hs.2.2.2.1]))
      (by norm_num))
  calc
    _ ≤ (2 * Real.sqrt (cutN η n + 1) * (3 * (n : ℝ))) * (2 : ℝ)^(-(cutN η n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by positivity)) (by positivity)
    _ ≤ (2 * (n : ℝ) * (3 * n)) * (n : ℝ)^(-(4 : ℝ)) := by gcongr
    _ ≤ (n : ℝ)^3 * (n : ℝ)^(-(4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℝ))]
    _ = (n : ℝ)^(-(1 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
      norm_num
    _ ≤ (n : ℝ)^(-(1 / 2 : ℝ) + 3 * η) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

lemma smaller {d : Type} [Fintype d] [DecidableEq d] {μ : d → ℝ}
    (x : JMode μ → ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    khorNorm ((t : ℂ) • x) ≤ khorNorm x := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2
end FockCut
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e)
    (η β α : ℝ) (hsc : ScaleConditions η β α) :
    (∀ (N : ℕ) (x : JMode μ → ℂ),
      arrMul (bOp x) (projLe N) - arrMul (projLe N) (bOp x) =
        arrMul (creationOp x) (projEq N) + arrMul (annihilationOp x) (projEq (N + 1))) ∧
    (∀ᶠ n : ℕ in Filter.atTop, ∀ x : JMode μ → ℂ, khorNorm x ≤ 3 * (n : ℝ) ^ betaBar β η →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        fockNorm (arrMulVec (arrMul (bOp x) (projLe (cutN η n)) - arrMul (projLe (cutN η n)) (bOp x))
            (coherentVec ((t : ℂ) • x))) ≤
          2 * Real.sqrt (cutN η n + 1) * khorNorm x * (2 : ℝ) ^ (-(cutN η n : ℝ) / 2) ∧
        fockNorm (arrMulVec (arrMul (bOp x) (projLe (cutN η n)) - arrMul (projLe (cutN η n)) (bOp x))
            (coherentVec ((t : ℂ) • x))) ≤ deltaN α η n) := by
  have _ := hρ₀
  have _ := he
  refine ⟨FockCut.comm, ?_⟩
  filter_upwards [CoherentTail.scale hsc, FockCut.decay hsc] with n hn hd
  intro x hx t ht
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((FockCut.smaller x ht).trans hx) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hp
  have layers := (CoherentTail.estimates ((t : ℂ) • x) hn.1
    ((mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 3)).trans hn.2)).2.1
  have hb := FockCut.estimate (cutN η n) x (coherentVec ((t : ℂ) • x)) (layers _ le_rfl).1
    ((layers _ (Nat.le_succ _)).1.trans (layers _ (Nat.le_succ _)).2)
  exact ⟨hb, hb.trans (hd _ hx)⟩
