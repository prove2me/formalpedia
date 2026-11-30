-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.haar_mass_centered_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:31:00.565291+00:00
-- url     : https://prove2.me/submissions/e648b485-9ced-4830-97c1-0722d2b65f69

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_b7.hex_55.Thm_BrickworkPorterThomas_Convergence_haar_column_tensor_moments
namespace BPT_F3V
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def V (j : ℕ) (π : Equiv.Perm (Fin j)) (w : Fin j → ι → ℝ) : ℝ :=
  ∑ x : Fin j → ι, if ∀ a, x a = x (π a) then ∏ a, w a (x a) else 0
omit [Fintype ι] [DecidableEq ι] in
lemma swap_inv {j : ℕ} (x : Fin (j + 1) → ι) (p : Fin (j + 1)) (h : x 0 = x p) (k : Fin (j + 1)) :
    x (Equiv.swap 0 p k) = x k := by
  rcases eq_or_ne k 0 with rfl | h0
  · simp [h]
  rcases eq_or_ne k p with rfl | hp
  · simp [h]
  · rw [Equiv.swap_apply_of_ne_of_ne h0 hp]
omit [Fintype ι] [DecidableEq ι] in
lemma cond_iff {j : ℕ} (x0 : ι) (x' : Fin j → ι) (p : Fin (j + 1)) (e : Equiv.Perm (Fin j)) :
    (∀ a, (Fin.cons x0 x' : Fin (j + 1) → ι) a =
        (Fin.cons x0 x' : Fin (j + 1) → ι) (Equiv.Perm.decomposeFin.symm (p, e) a)) ↔
      ((∀ i, x' i = x' (e i)) ∧ (Fin.cons x0 x' : Fin (j + 1) → ι) p = x0) := by
  set x : Fin (j + 1) → ι := Fin.cons x0 x' with hx
  constructor
  · intro h
    have h0 : x 0 = x p := by simpa [Equiv.Perm.decomposeFin_symm_apply_zero] using h 0
    refine ⟨fun i => ?_, by rw [← h0]; simp [x]⟩
    have := h i.succ
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, swap_inv x p h0] at this
    simpa [x] using this
  · rintro ⟨hi, hp⟩ a
    have h0 : x 0 = x p := by rw [hp]; simp [x]
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [Equiv.Perm.decomposeFin_symm_apply_zero]; exact h0
    · rw [Equiv.Perm.decomposeFin_symm_apply_succ, swap_inv x p h0]; simpa [x] using hi i
lemma V_gen (j : ℕ) (w : Fin (j + 1) → ι → ℝ) (p : Fin (j + 1)) (e : Equiv.Perm (Fin j)) :
    V (j + 1) (Equiv.Perm.decomposeFin.symm (p, e)) w =
      ∑ x' : Fin j → ι, (if ∀ i, x' i = x' (e i) then ∏ i, w i.succ (x' i) else 0) *
        ∑ x0 : ι, w 0 x0 * (if (Fin.cons x0 x' : Fin (j + 1) → ι) p = x0 then 1 else 0) := by
  classical
  unfold V
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  have hc := cond_iff x0 x' p e
  rw [show (Fin.consEquiv fun _ => ι) (x0, x') = (Fin.cons x0 x' : Fin (j + 1) → ι) from rfl]
  by_cases hB : ∀ i, x' i = x' (e i) <;>
    by_cases hA : (Fin.cons x0 x' : Fin (j + 1) → ι) p = x0
  · rw [if_pos (hc.mpr ⟨hB, hA⟩), if_pos hA, if_pos hB]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
  · rw [if_neg (fun h => hA (hc.mp h).2), if_neg hA]; ring
  · rw [if_neg (fun h => hB (hc.mp h).1), if_neg hB]; ring
  · rw [if_neg (fun h => hB (hc.mp h).1), if_neg hB]; ring
lemma V_zero (j : ℕ) (w : Fin (j + 1) → ι → ℝ) (e : Equiv.Perm (Fin j)) :
    V (j + 1) (Equiv.Perm.decomposeFin.symm (0, e)) w = (∑ z, w 0 z) * V j e (fun i => w i.succ) := by
  rw [V_gen]
  unfold V
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [Fin.cons_zero, if_true, mul_one]
  ring
lemma V_succ (j : ℕ) (w : Fin (j + 1) → ι → ℝ) (q : Fin j) (e : Equiv.Perm (Fin j)) :
    V (j + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) w =
      V j e (Function.update (fun i => w i.succ) q (fun z => w q.succ z * w 0 z)) := by
  rw [V_gen]
  unfold V
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [Fin.cons_succ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have : ∀ i, Function.update (fun i => w i.succ) q (fun z => w q.succ z * w 0 z) i (x' i) =
      w i.succ (x' i) * (if i = q then w 0 (x' q) else 1) := by
    intro i
    by_cases h : i = q
    · subst h; simp
    · simp [h]
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring
def ones {n : ℕ} (m : Fin n → ℕ) : ℕ := (Finset.univ.filter fun a => m a = 1).card
lemma ones_le {n : ℕ} (m : Fin n → ℕ) : ones m ≤ n := by
  unfold ones
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp
lemma pow_update {j : ℕ} (A : ι → ℝ) (m : Fin (j + 1) → ℕ) (q : Fin j) :
    Function.update (fun i : Fin j => fun z => A z ^ m i.succ) q
        (fun z => A z ^ m q.succ * A z ^ m 0) =
      fun i z => A z ^ (Function.update (fun i : Fin j => m i.succ) q (m q.succ + m 0) i) := by
  funext i z
  by_cases h : i = q
  · subst h; simp [pow_add]
  · simp [h]
lemma main_bound (A : ι → ℝ) (r : ℝ) (hr : 1 ≤ r) (h1 : ∑ z, A z = 0)
    (h2 : ∀ m : ℕ, 2 ≤ m → |∑ z, A z ^ m| ≤ r) :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (m : Fin n → ℕ), (∀ a, 1 ≤ m a) →
      ((∃ a, π a = a ∧ m a = 1) → V n π (fun a z => A z ^ m a) = 0) ∧
      |V n π (fun a z => A z ^ m a)| ≤ Real.sqrt r ^ (2 * n - ones m) := by
  have hρ : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; exact hr
  have hρ2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by linarith)
  intro n
  induction n with
  | zero =>
    intro π m _
    refine ⟨fun ⟨a, _⟩ => a.elim0, ?_⟩
    simp [V]
  | succ n ih =>
    intro π m hm
    obtain ⟨⟨p, e⟩, rfl⟩ : ∃ pe, Equiv.Perm.decomposeFin.symm pe = π :=
      ⟨Equiv.Perm.decomposeFin π, by simp⟩
    have hm' : ∀ i : Fin n, 1 ≤ m i.succ := fun i => hm _
    have hones : ones m = (if m 0 = 1 then 1 else 0) + ones (fun i : Fin n => m i.succ) := by
      unfold ones; rw [Fin.card_filter_univ_succ']
    cases p using Fin.cases with
    | zero =>
      rw [V_zero]
      have IH := ih e (fun i => m i.succ) hm'
      by_cases h0 : m 0 = 1
      · have hz : ∑ z, A z ^ m 0 = 0 := by rw [h0]; simpa using h1
        simp only [hz, zero_mul, abs_zero]
        exact ⟨fun _ => by trivial, by positivity⟩
      · refine ⟨?_, ?_⟩
        · rintro ⟨a, ha, ham⟩
          refine Fin.cases (fun ha ham => absurd ham h0) (fun i ha ham => ?_) a ha ham
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
            Fin.succ_inj] at ha
          rw [IH.1 ⟨i, ha, ham⟩, mul_zero]
        · rw [abs_mul]
          have hle := h2 (m 0) (by have := hm 0; omega)
          rw [hones, if_neg h0, zero_add]
          have hs := ones_le (fun i : Fin n => m i.succ)
          calc |∑ z, A z ^ m 0| * |V n e (fun i z => A z ^ m i.succ)|
              ≤ r * Real.sqrt r ^ (2 * n - ones (fun i : Fin n => m i.succ)) :=
                mul_le_mul hle IH.2 (abs_nonneg _) (by linarith)
            _ = Real.sqrt r ^ 2 * Real.sqrt r ^ (2 * n - ones (fun i : Fin n => m i.succ)) := by
                rw [hρ2]
            _ = Real.sqrt r ^ (2 * (n + 1) - ones (fun i : Fin n => m i.succ)) := by
                rw [← pow_add]; congr 1; omega
    | succ q =>
      rw [V_succ, pow_update]
      set m'' : Fin n → ℕ := Function.update (fun i : Fin n => m i.succ) q (m q.succ + m 0)
      have hm'' : ∀ i, 1 ≤ m'' i := by
        intro i; by_cases h : i = q
        · subst h; simp [m'']; have := hm 0; omega
        · simp [m'', h, hm' i]
      have IH := ih e m'' hm''
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, ham⟩
        refine Fin.cases (fun ha _ => ?_) (fun i ha ham => ?_) a ha ham
        · rw [Equiv.Perm.decomposeFin_symm_apply_zero] at ha
          exact absurd ha (Fin.succ_ne_zero q)
        · have hiq : i ≠ q := by
            intro h
            rw [h] at ha
            have h0 := Equiv.Perm.decomposeFin_symm_apply_zero (q.succ) e
            have : (Equiv.Perm.decomposeFin.symm (q.succ, e)) 0 =
                (Equiv.Perm.decomposeFin.symm (q.succ, e)) q.succ := by rw [h0, ha]
            exact absurd ((Equiv.injective _) this) (Fin.succ_ne_zero q).symm
          rw [Equiv.Perm.decomposeFin_symm_apply_succ] at ha
          have hfix : e i = i := by
            have h3 : (e i).succ = Equiv.swap 0 q.succ i.succ := by
              rw [← ha, Equiv.swap_apply_self]
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)
              (fun h => hiq (Fin.succ_inj.mp h)), Fin.succ_inj] at h3
            exact h3
          refine IH.1 ⟨i, hfix, ?_⟩
          simp [m'', hiq, ham]
      · have hs'' : ones (fun i : Fin n => m i.succ) ≤ ones m'' + 1 := by
          unfold ones
          calc (Finset.univ.filter fun i : Fin n => m i.succ = 1).card
              ≤ (insert q (Finset.univ.filter fun i : Fin n => m'' i = 1)).card := by
                refine Finset.card_le_card fun i hi => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
                by_cases h : i = q
                · exact Or.inl h
                · right; simp [m'', h, hi]
            _ ≤ _ := Finset.card_insert_le _ _
        have hle : 2 * n - ones m'' ≤ 2 * (n + 1) - ones m := by
          have := ones_le m''
          rw [hones]; split_ifs <;> omega
        calc _ ≤ Real.sqrt r ^ (2 * n - ones m'') := IH.2
          _ ≤ _ := pow_le_pow_right₀ hρ hle
lemma two_derange : ∀ n : ℕ, 2 * numDerangements (n + 2) ≤ (n + 2).factorial ∧
    2 * numDerangements (n + 3) ≤ (n + 3).factorial := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 3 = (n + 2) + 2 by ring, numDerangements_add_two, Nat.factorial_succ,
      Nat.factorial_succ (n + 2)]
    rw [show n + 2 + 1 = n + 3 by ring]
    have h3 : (n + 3).factorial = (n + 3) * (n + 2).factorial := Nat.factorial_succ _
    nlinarith [ih.1, ih.2]
end BPT_F3V
namespace BPT_F3I
open BrickworkPorterThomas.Convergence MeasureTheory
variable {κ : Type} [Fintype κ] [DecidableEq κ]
instance haarSU_prob : IsProbabilityMeasure (haarSU κ) := ⟨Measure.haarMeasure_self⟩
instance haarSU_haar : (haarSU κ).IsHaarMeasure := by unfold haarSU; infer_instance
lemma norm_pres (V : Matrix κ κ ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) (u : κ → ℂ) :
    ∑ y, ‖(Matrix.mulVec V u) y‖ ^ 2 = ∑ y, ‖u y‖ ^ 2 := by
  have hc : ∀ w : κ → ℂ, ((∑ y, ‖w y‖ ^ 2 : ℝ) : ℂ) = dotProduct (star w) w := by
    intro w
    push_cast
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [hc, hc, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.one_mulVec]
end BPT_F3I
open BPT_F3V BPT_F3I BrickworkPorterThomas.Convergence MeasureTheory in
theorem solution (N : ℕ) (T : Finset (Bits N)) (k : ℕ) (hk : 2 ≤ k)
    (hke : Even k) :
    ∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2 - (T.card : ℝ) / 2 ^ N) ^ k ∂haarLaw N ≤
      (k.factorial : ℝ) * (T.card : ℝ) ^ (k / 2) / (2 * ((2 : ℝ) ^ N) ^ k) := by
  classical
  set D : ℝ := (2 : ℝ) ^ N with hDdef
  set r : ℝ := (T.card : ℝ) with hrdef
  have hD : 0 < D := by positivity
  set p : ℝ := r / D with hpdef
  set u : Bits N → ℂ := Pi.single (zeroBits N) 1 with hudef
  have hu : ∑ y, ‖u y‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (zeroBits N)]
    · simp [u]
    · intro b _ hb; simp [u, Pi.single_apply, hb]
    · simp
  set ψ : SU (Bits N) → Bits N → ℂ := fun V => Matrix.mulVec V.val u with hψ
  have hψc : Continuous ψ := Continuous.matrix_mulVec continuous_subtype_val continuous_const
  have hcont : Continuous (fun U : QMat N => (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2 - r / D) ^ k) := by
    refine ((continuous_finset_sum _ fun y _ => ?_).sub continuous_const).pow k
    exact (((continuous_apply (zeroBits N)).comp (continuous_apply y)).norm).pow 2
  have hmap : ∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2 - r / D) ^ k ∂haarLaw N =
      ∫ V, (∑ y ∈ T, ‖ψ V y‖ ^ 2 - p) ^ k ∂haarSU (Bits N) := by
    rw [haarLaw, integral_map continuous_subtype_val.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [ψ, u, Matrix.mulVec_single_one, Matrix.col_apply, p]
  rw [hmap]
  have hRHS : 0 ≤ (k.factorial : ℝ) * r ^ (k / 2) / (2 * D ^ k) := by positivity
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · have hT : T = ∅ := Finset.card_eq_zero.mp h0
    have hr0 : r = 0 := by simp [r, h0]
    have : ∀ V : SU (Bits N), (∑ y ∈ T, ‖ψ V y‖ ^ 2 - p) ^ k = 0 := by
      intro V; rw [hT, Finset.sum_empty, hpdef, hr0, zero_div, sub_zero]
      exact zero_pow (by omega)
    simp_rw [this, integral_zero]
    exact hRHS
  have hr1 : 1 ≤ r := by simp only [r]; exact_mod_cast hpos
  have hcardU : (Finset.univ : Finset (Bits N)).card = 2 ^ N := by simp
  have hrD : r ≤ D := by
    simp only [r, D]
    have := Finset.card_le_univ T
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hpdef, div_le_one hD]; exact hrD
  set A : Bits N → ℝ := fun z => (if z ∈ T then 1 else 0) - p with hA
  have hsumind : ∑ z, (if z ∈ T then (1 : ℝ) else 0) = r := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsumU : ∑ _z : Bits N, (1 : ℝ) = D := by
    simp [D]
  have h1 : ∑ z, A z = 0 := by
    simp only [hA, Finset.sum_sub_distrib, hsumind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hpdef]
    push_cast
    field_simp
    ring
  have hAabs : ∀ z, |A z| ≤ 1 := by
    intro z; simp only [hA]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have h2 : ∀ m : ℕ, 2 ≤ m → |∑ z, A z ^ m| ≤ r := by
    intro m hm
    calc |∑ z, A z ^ m| ≤ ∑ z, |A z ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, A z ^ 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_pow, ← sq_abs (A z)]
          exact pow_le_pow_of_le_one (abs_nonneg _) (hAabs z) hm
      _ = r - p * r := by
          have : ∀ z, A z ^ 2 = (if z ∈ T then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2 := by
            intro z; simp only [hA]; split_ifs <;> ring
          simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hsumind, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          have hDp : ((2 ^ N : ℕ) : ℝ) * p ^ 2 = p * r := by
            rw [hpdef]; push_cast; rw [← hDdef]; field_simp
          rw [hDp]; ring
      _ ≤ r := by nlinarith
  have hpsi1 : ∀ V : SU (Bits N), ∑ z, ‖ψ V z‖ ^ 2 = 1 := by
    intro V
    rw [norm_pres V.val (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1 u, hu]
  have hexpand : ∀ V, (∑ y ∈ T, ‖ψ V y‖ ^ 2 - p) = ∑ z, A z * ‖ψ V z‖ ^ 2 := by
    intro V
    simp only [hA, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpsi1, mul_one, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hexp : ∀ V, (∑ y ∈ T, ‖ψ V y‖ ^ 2 - p) ^ k =
      ∑ x : Fin k → Bits N, (∏ a, A (x a)) * ∏ a, ‖ψ V (x a)‖ ^ 2 := by
    intro V
    rw [hexpand, ← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib]
  have hP : ∀ x : Fin k → Bits N, ∫ V, ∏ a, ‖ψ V (x a)‖ ^ 2 ∂haarSU (Bits N) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ a, x a = x (π a)).card : ℝ) /
        ∏ i : Fin k, ((2 : ℝ) ^ N + (i : ℕ)) := by
    intro x
    have h := haar_column_tensor_moments N u hu k x x
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have hint : ∀ x : Fin k → Bits N,
      Integrable (fun V => (∏ a, A (x a)) * ∏ a, ‖ψ V (x a)‖ ^ 2) (haarSU (Bits N)) := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (continuous_finset_prod _ fun a _ => ?_)
    exact (((continuous_apply (x a)).comp hψc).norm).pow 2
  set P : ℝ := ∏ i : Fin k, ((2 : ℝ) ^ N + (i : ℕ)) with hPdef
  have hPpos : 0 < P := Finset.prod_pos fun i _ => by positivity
  have hPge : D ^ k ≤ P := by
    rw [hPdef, ← Fin.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by simp [D]
  simp_rw [hexp]
  rw [integral_finset_sum _ fun x _ => hint x]
  simp_rw [integral_const_mul, hP]
  have hSV : ∑ x : Fin k → Bits N, (∏ a, A (x a)) *
      (((Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ a, x a = x (π a)).card : ℝ) / P) =
      (∑ π : Equiv.Perm (Fin k), V k π (fun _ z => A z ^ (1 : ℕ))) / P := by
    unfold V
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [pow_one]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hSV]
  have MB := main_bound A r hr1 h1 h2 k
  have hones : ones (fun _ : Fin k => (1 : ℕ)) = k := by simp [ones]
  have hterm : ∀ π : Equiv.Perm (Fin k), |V k π (fun _ z => A z ^ (1 : ℕ))| ≤
      (if ∀ a, π a ≠ a then Real.sqrt r ^ k else 0) := by
    intro π
    have hb := MB π (fun _ => 1) (fun _ => le_rfl)
    split_ifs with hder
    · have := hb.2; rw [hones, show 2 * k - k = k by omega] at this; exact this
    · simp only [not_forall, not_not] at hder
      obtain ⟨a, ha⟩ := hder
      rw [hb.1 ⟨a, ha, rfl⟩, abs_zero]
  have hsum : |∑ π : Equiv.Perm (Fin k), V k π (fun _ z => A z ^ (1 : ℕ))| ≤
      (numDerangements k : ℝ) * Real.sqrt r ^ k := by
    calc _ ≤ ∑ π : Equiv.Perm (Fin k), |V k π (fun _ z => A z ^ (1 : ℕ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ π : Equiv.Perm (Fin k), (if ∀ a, π a ≠ a then Real.sqrt r ^ k else 0) :=
          Finset.sum_le_sum fun π _ => hterm π
      _ = (numDerangements k : ℝ) * Real.sqrt r ^ k := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have := card_derangements_eq_numDerangements (Fin k)
          rw [Fintype.card_fin] at this
          rw [← this, ← Fintype.card_coe]
          norm_cast
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun π => by simp [derangements])
  have hder : 2 * (numDerangements k : ℝ) ≤ k.factorial := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact_mod_cast (two_derange n).1
  have hρk : Real.sqrt r ^ k = r ^ (k / 2) := by
    obtain ⟨t, ht⟩ := hke
    rw [ht, show t + t = 2 * t by ring, pow_mul, Real.sq_sqrt (by linarith),
      Nat.mul_div_cancel_left t (by norm_num)]
  calc (∑ π : Equiv.Perm (Fin k), V k π (fun _ z => A z ^ (1 : ℕ))) / P
      ≤ |∑ π : Equiv.Perm (Fin k), V k π (fun _ z => A z ^ (1 : ℕ))| / P :=
        div_le_div_of_nonneg_right (le_abs_self _) hPpos.le
    _ ≤ ((numDerangements k : ℝ) * Real.sqrt r ^ k) / P :=
        div_le_div_of_nonneg_right hsum hPpos.le
    _ ≤ ((numDerangements k : ℝ) * Real.sqrt r ^ k) / D ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hPge
    _ ≤ (k.factorial : ℝ) * r ^ (k / 2) / (2 * D ^ k) := by
        rw [hρk, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ r ^ (k / 2) * D ^ k := by positivity
        nlinarith
