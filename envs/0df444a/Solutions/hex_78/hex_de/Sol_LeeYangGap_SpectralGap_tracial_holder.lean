-- Prove2me | solution 1 for LeeYangGap.SpectralGap.tracial_holder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:45:50.61798+00:00
-- url     : https://prove2.me/submissions/6fc77f5a-e2e7-49f8-8c7f-6632507ed49b

import Mathlib
import Definitions.hex_fc.hex_60.Def_LeeYangGap_SpectralGap_Analytic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open LeeYangGap.SpectralGap

namespace THaux
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma entry_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  calc ‖A i j‖ = ‖(T (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i‖ := by
        rw [Matrix.toEuclideanCLM_toLp]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    _ ≤ ‖T (WithLp.toLp 2 (Pi.single j (1 : ℂ)))‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ ι)‖ := T.le_opNorm _
    _ = ‖T‖ := by simp

lemma trace_norm_le (A : Matrix ι ι ℂ) : ‖Matrix.trace A‖ ≤ Fintype.card ι * ‖A‖ := by
  unfold Matrix.trace
  calc ‖∑ i, Matrix.diag A i‖ ≤ ∑ i, ‖Matrix.diag A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ => entry_le A i i
    _ = _ := by simp

lemma diag_norm_le (d : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ l, ‖d l‖ ≤ C) :
    ‖(Matrix.diagonal d : Matrix ι ι ℂ)‖ ≤ C := by
  rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hC).2 hd

lemma conj_norm_le (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖star (U : Matrix ι ι ℂ) * A * U‖ ≤ ‖A‖ := by
  rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]

lemma conj_norm_le' (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖(U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)‖ ≤ ‖A‖ := by
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- complex powers of a nonnegative vector, with value `0` at zero entries -/
def dq (q : ι → ℝ) (w : ℂ) : ι → ℂ :=
  fun l => if q l = 0 then 0 else Complex.exp (w * (Real.log (q l) : ℂ))

lemma norm_dq_le_one (q : ι → ℝ) (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1) (w : ℂ)
    (hw : 0 ≤ w.re) (l : ι) : ‖dq q w l‖ ≤ 1 := by
  unfold dq; split_ifs with h
  · simp
  · rw [Complex.norm_exp]
    have : (w * (Real.log (q l) : ℂ)).re = w.re * Real.log (q l) := by simp
    rw [this, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hw (Real.log_nonpos (hq0 l) (hq1 l))

lemma norm_dq_le (q : ι → ℝ) (hq0 : ∀ l, 0 ≤ q l) (w : ℂ) (l : ι) :
    ‖dq q w l‖ ≤ q l ^ w.re := by
  unfold dq; split_ifs with h
  · simp only [norm_zero]; exact Real.rpow_nonneg (hq0 l) _
  · have hpos : 0 < q l := lt_of_le_of_ne (hq0 l) (Ne.symm h)
    rw [Complex.norm_exp, Real.rpow_def_of_pos hpos]
    apply le_of_eq; congr 1; simp [mul_comm]

lemma dq_real (q : ι → ℝ) (hq0 : ∀ l, 0 ≤ q l) (b : ℝ) (hb : 0 < b ∨ ∀ l, 0 < q l) :
    dq q (b : ℂ) = fun l => ((q l ^ b : ℝ) : ℂ) := by
  funext l
  unfold dq
  split_ifs with h
  · rcases hb with hb | hb
    · rw [h, Real.zero_rpow hb.ne']; simp
    · exact absurd h (hb l).ne'
  · have hpos : 0 < q l := lt_of_le_of_ne (hq0 l) (Ne.symm h)
    rw [Real.rpow_def_of_pos hpos]; push_cast; ring_nf

def Xm (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) (w : ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * Matrix.diagonal (dq q w) * star (U : Matrix ι ι ℂ)

lemma Xm_norm_le (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) (hq0 : ∀ l, 0 ≤ q l)
    (hq1 : ∀ l, q l ≤ 1) (w : ℂ) (hw : 0 ≤ w.re) : ‖Xm U q w‖ ≤ 1 :=
  (conj_norm_le' U _).trans (diag_norm_le _ 1 zero_le_one (norm_dq_le_one q hq0 hq1 w hw))

lemma norm_list_prod_le (L : List (Matrix ι ι ℂ)) : ‖L.prod‖ ≤ (L.map (‖·‖)).prod := by
  induction L with
  | nil =>
    simp only [List.prod_nil, List.map_nil]
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  | cons a L ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

lemma ofFn_norm_prod_le {r : ℕ} (g : Fin r → Matrix ι ι ℂ) :
    ‖(List.ofFn g).prod‖ ≤ ∏ i, ‖g i‖ := by
  refine (norm_list_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]; rfl

def FF {r : ℕ} (A : Fin r → Matrix ι ι ℂ) (U : Fin r → Matrix.unitaryGroup ι ℂ)
    (p : Fin r → ι → ℝ) (w : Fin r → ℂ) : ℂ :=
  Matrix.trace (List.ofFn (fun i => A i * Xm (U i) (p i) (w i))).prod

lemma FF_crude {r : ℕ} (A : Fin r → Matrix ι ι ℂ) (U : Fin r → Matrix.unitaryGroup ι ℂ)
    (p : Fin r → ι → ℝ) (hp0 : ∀ i l, 0 ≤ p i l) (hp1 : ∀ i l, p i l ≤ 1)
    (w : Fin r → ℂ) (hw : ∀ i, 0 ≤ (w i).re) :
    ‖FF A U p w‖ ≤ Fintype.card ι * ∏ i, ‖A i‖ := by
  refine (trace_norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (ofFn_norm_prod_le _).trans (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_)
  calc ‖A i * Xm (U i) (p i) (w i)‖ ≤ ‖A i‖ * ‖Xm (U i) (p i) (w i)‖ := norm_mul_le _ _
    _ ≤ ‖A i‖ * 1 := mul_le_mul_of_nonneg_left
        (Xm_norm_le _ _ (hp0 i) (hp1 i) _ (hw i)) (norm_nonneg _)
    _ = ‖A i‖ := mul_one _

/-- `|Tr(M U D U*)| ≤ ‖M‖ ∑ |D_l|` -/
lemma trace_conj_le (M : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) :
    ‖Matrix.trace (M * ((U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ)))‖ ≤
      ‖M‖ * ∑ l, ‖d l‖ := by
  have h : Matrix.trace (M * ((U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ))) =
      Matrix.trace ((star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)) * Matrix.diagonal d) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h]
  set N := star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  calc ‖∑ l, N l l * d l‖ ≤ ∑ l, ‖N l l * d l‖ := norm_sum_le _ _
    _ ≤ ∑ l, ‖M‖ * ‖d l‖ := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((entry_le N l l).trans (conj_norm_le U M)) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

lemma split_prod {M : Type*} [Monoid M] {r : ℕ} (g : Fin r → M) (j : Fin r) :
    (List.ofFn g).prod =
      ((List.ofFn g).take j).prod * (g j * ((List.ofFn g).drop (j + 1)).prod) := by
  conv_lhs => rw [← List.prod_take_mul_prod_drop (List.ofFn g) j]
  congr 1
  rw [List.drop_eq_getElem_cons (by simp)]
  simp [List.prod_cons]

lemma take_ofFn_congr {M : Type*} {r : ℕ} (f f' : Fin r → M) (j : Fin r)
    (h : ∀ i : Fin r, i.val < j.val → f i = f' i) :
    (List.ofFn f).take j = (List.ofFn f').take j := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_take, List.getElem_ofFn]
  apply h
  simp only [List.length_take, List.length_ofFn] at h1
  simp; omega

lemma drop_ofFn_congr {M : Type*} {r : ℕ} (f f' : Fin r → M) (j : Fin r)
    (h : ∀ i : Fin r, j.val < i.val → f i = f' i) :
    (List.ofFn f).drop (j + 1) = (List.ofFn f').drop (j + 1) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_drop, List.getElem_ofFn]
  apply h
  simp; omega

/-- base case: one index carries the whole real part -/
lemma FF_base {r : ℕ} (N : ℝ) (A : Fin r → Matrix ι ι ℂ) (U : Fin r → Matrix.unitaryGroup ι ℂ)
    (p : Fin r → ι → ℝ) (hp0 : ∀ i l, 0 ≤ p i l) (hp1 : ∀ i l, p i l ≤ 1)
    (hpN : ∀ i, ∑ l, p i l ^ N ≤ 1)
    (w : Fin r → ℂ) (j : Fin r) (hj : (w j).re = N) (hw : ∀ i, i ≠ j → (w i).re = 0) :
    ‖FF A U p w‖ ≤ ∏ i, ‖A i‖ := by
  set g : Fin r → Matrix ι ι ℂ := fun i => A i * Xm (U i) (p i) (w i) with hg
  set P := ((List.ofFn g).take j).prod
  set Q := ((List.ofFn g).drop (j + 1)).prod
  have hF : FF A U p w = Matrix.trace ((Q * P * A j) * Xm (U j) (p j) (w j)) := by
    unfold FF
    rw [split_prod g j]
    change Matrix.trace (P * (A j * Xm (U j) (p j) (w j) * Q)) = _
    rw [show P * (A j * Xm (U j) (p j) (w j) * Q) = (P * (A j * Xm (U j) (p j) (w j))) * Q by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hsum : ∑ l, ‖dq (p j) (w j) l‖ ≤ 1 :=
    (Finset.sum_le_sum fun l _ => norm_dq_le (p j) (hp0 j) (w j) l).trans (by rw [hj]; exact hpN j)
  -- the real numbers
  set c : Fin r → ℝ := fun i => if i = j then ‖A j‖ else ‖g i‖ with hc
  have hc_le : ∀ i, c i ≤ ‖A i‖ := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [hc]
    · simp only [hc, if_neg hij]
      calc ‖g i‖ ≤ ‖A i‖ * ‖Xm (U i) (p i) (w i)‖ := norm_mul_le _ _
        _ ≤ ‖A i‖ * 1 := mul_le_mul_of_nonneg_left
            (Xm_norm_le _ _ (hp0 i) (hp1 i) _ (by rw [hw i hij])) (norm_nonneg _)
        _ = ‖A i‖ := mul_one _
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    by_cases hij : i = j
    · simp [hc, hij]
    · simp [hc, hij]
  have hPn : ‖P‖ ≤ ((List.ofFn c).take j).prod := by
    refine (norm_list_prod_le _).trans (le_of_eq ?_)
    rw [List.map_take, List.map_ofFn]
    exact congrArg List.prod <| take_ofFn_congr _ _ j fun i hi => by
      have : i ≠ j := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      simp [hc, this, Function.comp_def]
  have hQn : ‖Q‖ ≤ ((List.ofFn c).drop (j + 1)).prod := by
    refine (norm_list_prod_le _).trans (le_of_eq ?_)
    rw [List.map_drop, List.map_ofFn]
    exact congrArg List.prod <| drop_ofFn_congr _ _ j fun i hi => by
      have : i ≠ j := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      simp [hc, this, Function.comp_def]
  have hprod : ((List.ofFn c).take j).prod * (c j * ((List.ofFn c).drop (j + 1)).prod) ≤
      ∏ i, ‖A i‖ := by
    rw [← split_prod c j, List.prod_ofFn]
    exact Finset.prod_le_prod (fun i _ => hc0 i) fun i _ => hc_le i
  have hcj : c j = ‖A j‖ := by simp [hc]
  have hT0 : 0 ≤ ((List.ofFn c).take j).prod := List.prod_nonneg fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx); exact hc0 i
  have hD0 : 0 ≤ ((List.ofFn c).drop (j + 1)).prod := List.prod_nonneg fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hx); exact hc0 i
  rw [hF]
  unfold Xm
  refine (trace_conj_le _ _ _).trans ?_
  calc ‖Q * P * A j‖ * ∑ l, ‖dq (p j) (w j) l‖ ≤ ‖Q * P * A j‖ * 1 :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ‖Q * P * A j‖ := mul_one _
    _ ≤ ‖Q‖ * ‖P‖ * ‖A j‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((List.ofFn c).drop (j + 1)).prod * ((List.ofFn c).take j).prod * ‖A j‖ := by
        gcongr
    _ = ((List.ofFn c).take j).prod * (c j * ((List.ofFn c).drop (j + 1)).prod) := by
        rw [hcj]; ring
    _ ≤ _ := hprod

/-- entrywise differentiability -/
def ED (F : ℂ → Matrix ι ι ℂ) : Prop := ∀ a c, Differentiable ℂ (fun z => F z a c)

lemma ED_const (M : Matrix ι ι ℂ) : ED (fun _ : ℂ => M) := fun _ _ => differentiable_const _

lemma ED_mul (F G : ℂ → Matrix ι ι ℂ) (hF : ED F) (hG : ED G) : ED (fun z => F z * G z) := by
  intro a c
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ => (hF a k).mul (hG k c)

lemma ED_diag (q : ι → ℝ) (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    ED (fun z => (Matrix.diagonal (dq q (g z)) : Matrix ι ι ℂ)) := by
  intro a c
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · unfold dq
    split_ifs with h'
    · exact differentiable_const _
    · exact (hg.mul_const _).cexp
  · exact differentiable_const _

lemma ED_Xm (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    ED (fun z => Xm U q (g z)) := by
  unfold Xm
  exact ED_mul _ _ (ED_mul _ _ (ED_const _) (ED_diag q g hg)) (ED_const _)

lemma ED_prod : ∀ (r : ℕ) (F : Fin r → ℂ → Matrix ι ι ℂ), (∀ i, ED (F i)) →
    ED (fun z => (List.ofFn (fun i => F i z)).prod)
  | 0, F, _ => by simpa using ED_const (1 : Matrix ι ι ℂ)
  | r + 1, F, hF => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact ED_mul _ _ (hF 0) (ED_prod r (fun i => F i.succ) fun i => hF i.succ)

lemma ED_trace (F : ℂ → Matrix ι ι ℂ) (hF : ED F) : Differentiable ℂ (fun z => Matrix.trace (F z)) := by
  simp only [Matrix.trace, Matrix.diag]
  exact Differentiable.fun_sum fun a _ => hF a a

/-- three lines with equal bounds -/
lemma interp (f : ℂ → ℂ) (s K : ℝ) (hs : 0 < s) (hf : Differentiable ℂ f)
    (hB : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 s))
    (h0 : ∀ y : ℝ, ‖f (y * Complex.I)‖ ≤ K) (h1 : ∀ y : ℝ, ‖f (s + y * Complex.I)‖ ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (hts : t ≤ s) : ‖f t‖ ≤ K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h0 0)
  have hmem : (t : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 s := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, ht0, hts]
  have := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (a := K) (b := K)
    hs hmem hf.diffContOnCl hB
    (fun z hz => by
      have hz' : z.re = 0 := hz
      have : z = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hz']
      rw [this]; exact h0 _)
    (fun z hz => by
      have hz' : z.re = s := hz
      have : z = (s : ℂ) + (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hz']
      rw [this]; exact h1 _)
  rw [← Real.rpow_add' hK (by simp)] at this
  simpa using this

/-- the two-index deformation -/
def Wd {r : ℕ} (w : Fin r → ℂ) (j m : Fin r) (s : ℝ) (z : ℂ) : Fin r → ℂ :=
  Function.update (Function.update w m (w m - ((w m).re : ℂ) + (s : ℂ) * (1 - z))) j
    (w j - ((w j).re : ℂ) + (s : ℂ) * z)

lemma Wd_re {r : ℕ} (w : Fin r → ℂ) (j m : Fin r) (hjm : j ≠ m) (s : ℝ) (z : ℂ) (i : Fin r) :
    (Wd w j m s z i).re = if i = j then s * z.re else if i = m then s * (1 - z.re) else (w i).re := by
  unfold Wd
  by_cases hij : i = j
  · subst hij; simp
  · by_cases him : i = m
    · subst him; simp [hij]
    · simp [hij, him, Function.update_of_ne]

lemma Wd_diff {r : ℕ} (w : Fin r → ℂ) (j m : Fin r) (s : ℝ) (i : Fin r) :
    Differentiable ℂ (fun z => Wd w j m s z i) := by
  unfold Wd
  by_cases hij : i = j
  · subst hij; simp only [Function.update_self]; fun_prop
  · by_cases him : i = m
    · subst him; simp only [Function.update_of_ne hij, Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hij, Function.update_of_ne him]; fun_prop

lemma Wd_sum {r : ℕ} (w : Fin r → ℂ) (j m : Fin r) (hjm : j ≠ m) (z : ℂ) :
    ∑ i, (Wd w j m ((w j).re + (w m).re) z i).re = ∑ i, (w i).re := by
  have h : ∀ i, (Wd w j m ((w j).re + (w m).re) z i).re = (w i).re +
      ((if i = j then ((w j).re + (w m).re) * z.re - (w j).re else 0) +
       (if i = m then ((w j).re + (w m).re) * (1 - z.re) - (w m).re else 0)) := by
    intro i
    rw [Wd_re w j m hjm]
    by_cases hij : i = j
    · subst hij; simp [hjm]
    · by_cases him : i = m
      · subst him; simp [hij]
      · simp [hij, him]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem FF_main {r : ℕ} (N : ℝ) (hN : 0 < N) (A : Fin r → Matrix ι ι ℂ)
    (U : Fin r → Matrix.unitaryGroup ι ℂ)
    (p : Fin r → ι → ℝ) (hp0 : ∀ i l, 0 ≤ p i l) (hpN : ∀ i, ∑ l, p i l ^ N ≤ 1) :
    ∀ (k : ℕ) (w : Fin r → ℂ), (Finset.univ.filter (fun i => 0 < (w i).re)).card ≤ k →
      (∀ i, 0 ≤ (w i).re) → ∑ i, (w i).re = N → ‖FF A U p w‖ ≤ ∏ i, ‖A i‖ := by
  have hp1 : ∀ i l, p i l ≤ 1 := by
    intro i l
    by_contra hcon
    push Not at hcon
    have h1 : 1 < p i l ^ N := Real.one_lt_rpow hcon hN
    have h2 : p i l ^ N ≤ ∑ l', p i l' ^ N :=
      Finset.single_le_sum (f := fun l' => p i l' ^ N) (fun l' _ => Real.rpow_nonneg (hp0 i l') _)
        (Finset.mem_univ l)
    linarith [hpN i]
  intro k
  induction k with
  | zero =>
    intro w hcard hw hsum
    have hall : ∀ i, (w i).re = 0 := by
      intro i
      have : i ∉ Finset.univ.filter (fun i => 0 < (w i).re) := by
        rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
        simp
      simp at this
      exact le_antisymm this (hw i)
    simp [hall] at hsum
    linarith
  | succ k ih =>
    intro w hcard hw hsum
    set S := Finset.univ.filter (fun i => 0 < (w i).re) with hS
    by_cases h1 : S.card ≤ 1
    · -- base case
      have hne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall : ∀ i, (w i).re = 0 := by
          intro i
          have : i ∉ S := by rw [hemp]; simp
          simp [hS] at this
          exact le_antisymm this (hw i)
        simp [hall] at hsum; linarith
      obtain ⟨j, hj⟩ := hne
      have hoth : ∀ i, i ≠ j → (w i).re = 0 := by
        intro i hij
        have : i ∉ S := by
          intro hi
          exact hij (Finset.card_le_one.mp h1 i hi j hj)
        simp [hS] at this
        exact le_antisymm this (hw i)
      have hjN : (w j).re = N := by
        rw [← hsum, Finset.sum_eq_single j (fun i _ hij => hoth i hij) (by simp)]
      exact FF_base N A U p hp0 hp1 hpN w j hjN hoth
    · push Not at h1
      obtain ⟨j, hj, m, hm, hjm⟩ := Finset.one_lt_card.mp h1
      have hjpos : 0 < (w j).re := (Finset.mem_filter.mp hj).2
      have hmpos : 0 < (w m).re := (Finset.mem_filter.mp hm).2
      set a := (w j).re
      set b := (w m).re
      set s := a + b with hs
      have hspos : 0 < s := by linarith
      set f : ℂ → ℂ := fun z => FF A U p (Wd w j m s z) with hf
      -- boundary bounds via IH
      have hbdry : ∀ z : ℂ, (z.re = 0 ∨ z.re = 1) → ‖f z‖ ≤ ∏ i, ‖A i‖ := by
        intro z hz
        apply ih
        · -- card
          have hsub : Finset.univ.filter (fun i => 0 < (Wd w j m s z i).re) ⊆
              if z.re = 0 then S.erase j else S.erase m := by
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            rw [Wd_re w j m hjm] at hi'
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl] at hi'
              rcases hz with hz | hz
              · rw [hz] at hi'; simp at hi'
              · rw [if_neg (by rw [hz]; norm_num)]
                exact Finset.mem_erase.mpr ⟨hjm, hj⟩
            · rw [if_neg hij] at hi'
              by_cases him : i = m
              · subst him
                rcases hz with hz | hz
                · rw [if_pos hz]; exact Finset.mem_erase.mpr ⟨hij, hm⟩
                · rw [if_pos rfl, hz] at hi'; simp at hi'
              · rw [if_neg him] at hi'
                have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
                split_ifs
                · exact Finset.mem_erase.mpr ⟨hij, hiS⟩
                · exact Finset.mem_erase.mpr ⟨him, hiS⟩
          refine (Finset.card_le_card hsub).trans ?_
          split_ifs
          · rw [Finset.card_erase_of_mem hj]; omega
          · rw [Finset.card_erase_of_mem hm]; omega
        · intro i
          rw [Wd_re w j m hjm]
          split_ifs
          · rcases hz with hz | hz <;> rw [hz] <;> linarith
          · rcases hz with hz | hz <;> rw [hz] <;> linarith
          · exact hw i
        · rw [Wd_sum w j m hjm, hsum]
      have hdiff : Differentiable ℂ f := by
        have := ED_trace _ (ED_prod r (fun i z => A i * Xm (U i) (p i) (Wd w j m s z i))
          fun i => ED_mul _ _ (ED_const _) (ED_Xm (U i) (p i) _ (Wd_diff w j m s i)))
        exact this
      have hbdd : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
        refine ⟨Fintype.card ι * ∏ i, ‖A i‖, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hz0 : 0 ≤ z.re := hz.1
        have hz1 : z.re ≤ 1 := hz.2
        apply FF_crude A U p hp0 hp1
        intro i
        rw [Wd_re w j m hjm]
        split_ifs
        · positivity
        · nlinarith
        · exact hw i
      have key := interp f 1 (∏ i, ‖A i‖) one_pos hdiff hbdd
        (fun y => hbdry _ (Or.inl (by simp)))
        (fun y => hbdry _ (Or.inr (by simp)))
        (a / s) (div_nonneg hjpos.le hspos.le) (by rw [div_le_one hspos]; linarith)
      have hW : Wd w j m s ((a / s : ℝ) : ℂ) = w := by
        funext i
        unfold Wd
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self]
          apply Complex.ext
          · simp [a]; field_simp
          · simp
        · by_cases him : i = m
          · subst him; simp only [Function.update_of_ne hij, Function.update_self]
            apply Complex.ext
            · simp [b]; field_simp; ring
            · simp
          · simp only [Function.update_of_ne hij, Function.update_of_ne him]
      have : f ((a / s : ℝ) : ℂ) = FF A U p w := by simp only [hf, hW]
      rw [← this]; exact key

lemma realPower_decomp (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (b : ℝ) :
    realPower B b = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun l => ((hB.eigenvalues l ^ b : ℝ) : ℂ)) *
        star (hB.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold realPower
  rw [hB.cfc_eq (fun x : ℝ => x ^ b), Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma trace_conj_eq (U : Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    Matrix.trace ((U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ)) = Matrix.trace D := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem U.2, Matrix.one_mul]

lemma schatten_eq (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (N : ℝ) :
    schattenPSD B N = (∑ l, hB.eigenvalues l ^ N) ^ (1 / N) := by
  unfold schattenPSD
  rw [realPower_decomp B hB, trace_conj_eq]
  congr 1
  simp [Matrix.trace, Matrix.diagonal]

lemma prod_smul_ofFn : ∀ {r : ℕ} (c : Fin r → ℂ) (M : Fin r → Matrix ι ι ℂ),
    (List.ofFn (fun i => c i • M i)).prod = (∏ i, c i) • (List.ofFn M).prod
  | 0, c, M => by simp
  | r + 1, c, M => by
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    rw [prod_smul_ofFn (fun i => c i.succ) (fun i => M i.succ), smul_mul_smul_comm]

end THaux

open THaux in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (A B : Fin r → Operator ι) (b : Fin r → ℝ)
    (hB : ∀ i, (B i).PosSemidef) (hb : ∀ i, 0 ≤ b i)
    (hN : 0 < ∑ i, b i) :
    ‖Matrix.trace ((List.ofFn (fun i : Fin r => A i * realPower (B i) (b i))).prod)‖ ≤
      (∏ i, ‖A i‖) * ∏ i, (schattenPSD (B i) (∑ j, b j)) ^ (b i) := by
  set N := ∑ j, b j with hNdef
  have hH : ∀ i, (B i).IsHermitian := fun i => (hB i).1
  have hev0 : ∀ i l, 0 ≤ (hH i).eigenvalues l := fun i l => (hB i).eigenvalues_nonneg l
  have hsch0 : ∀ i, 0 ≤ schattenPSD (B i) N := fun i => by
    rw [schatten_eq _ (hH i)]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hev0 i l) _) _
  have hRHS0 : 0 ≤ (∏ i, ‖A i‖) * ∏ i, (schattenPSD (B i) N) ^ (b i) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hsch0 i) _)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : ∀ M : Matrix ι ι ℂ, Matrix.trace M = 0 := fun M => by simp [Matrix.trace]
    rw [this, norm_zero]; exact hRHS0
  -- per-index spectral data
  let U' : Fin r → Matrix.unitaryGroup ι ℂ := fun i => if b i = 0 then 1 else (hH i).eigenvectorUnitary
  let e : Fin r → ι → ℝ := fun i => if b i = 0 then fun _ => 1 else (hH i).eigenvalues
  let S : Fin r → ℝ := fun i => (∑ l, e i l ^ N) ^ (1 / N)
  have he0 : ∀ i l, 0 ≤ e i l := fun i l => by
    by_cases h : b i = 0
    · simp [e, h]
    · simp only [e, if_neg h]; exact hev0 i l
  have hS0 : ∀ i, 0 ≤ S i := fun i =>
    Real.rpow_nonneg (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (he0 i l) _) _
  have hF2 : ∀ i, realPower (B i) (b i) = (U' i : Matrix ι ι ℂ) *
      Matrix.diagonal (fun l => ((e i l ^ b i : ℝ) : ℂ)) * star (U' i : Matrix ι ι ℂ) := by
    intro i
    rw [realPower_decomp _ (hH i)]
    by_cases h : b i = 0
    · simp only [U', e, if_pos h, h, Real.rpow_zero]
      simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one,
        Unitary.mul_star_self_of_mem (hH i).eigenvectorUnitary.2, OneMemClass.coe_one, star_one]
    · simp only [U', e, if_neg h]
  have hF3 : ∀ i, schattenPSD (B i) N ^ b i = S i ^ b i := by
    intro i
    by_cases h : b i = 0
    · rw [h, Real.rpow_zero, Real.rpow_zero]
    · rw [schatten_eq _ (hH i)]; simp only [S, e, if_neg h]
  rw [Finset.prod_congr rfl (fun i _ => hF3 i)]
  by_cases hSpos : ∀ i, 0 < S i
  · -- normalized case
    let p : Fin r → ι → ℝ := fun i l => e i l / S i
    have hp0 : ∀ i l, 0 ≤ p i l := fun i l => div_nonneg (he0 i l) (hS0 i)
    have hSN : ∀ i, S i ^ N = ∑ l, e i l ^ N := fun i => by
      simp only [S, one_div]
      exact Real.rpow_inv_rpow (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (he0 i l) _) hN.ne'
    have hpN : ∀ i, ∑ l, p i l ^ N ≤ 1 := fun i => by
      simp only [p, Real.div_rpow (he0 i _) (hS0 i)]
      rw [← Finset.sum_div, ← hSN i, div_self (Real.rpow_pos_of_pos (hSpos i) N).ne']
    have hX : ∀ i, realPower (B i) (b i) = ((S i ^ b i : ℝ) : ℂ) • Xm (U' i) (p i) (b i) := by
      intro i
      rw [hF2 i]
      unfold Xm
      have hpos_or : 0 < b i ∨ ∀ l, 0 < p i l := by
        by_cases h : b i = 0
        · right; intro l; simp only [p, e, if_pos h]; exact div_pos one_pos (hSpos i)
        · left; exact lt_of_le_of_ne (hb i) (Ne.symm h)
      rw [dq_real (p i) (hp0 i) (b i) hpos_or]
      have : (fun l => ((e i l ^ b i : ℝ) : ℂ)) =
          ((S i ^ b i : ℝ) : ℂ) • (fun l => ((p i l ^ b i : ℝ) : ℂ)) := by
        funext l
        simp only [Pi.smul_apply, smul_eq_mul, p]
        rw [Real.div_rpow (he0 i l) (hS0 i)]
        have : (S i ^ b i) ≠ 0 := (Real.rpow_pos_of_pos (hSpos i) _).ne'
        push_cast; field_simp
      rw [this, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    have hlist : (List.ofFn (fun i : Fin r => A i * realPower (B i) (b i))) =
        List.ofFn (fun i => ((S i ^ b i : ℝ) : ℂ) • (A i * Xm (U' i) (p i) (b i))) := by
      congr 1; funext i; rw [hX i, Matrix.mul_smul]
    rw [hlist, prod_smul_ofFn, Matrix.trace_smul, smul_eq_mul, norm_mul]
    have hmain := FF_main N hN A U' p hp0 hpN r (fun i => (b i : ℂ))
      ((Finset.card_filter_le _ _).trans (by simp)) (fun i => by simpa using hb i)
      (by simp [hNdef])
    have hc : ‖∏ i, ((S i ^ b i : ℝ) : ℂ)‖ = ∏ i, S i ^ b i := by
      rw [norm_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hS0 i) _)]
    rw [hc, mul_comm]
    exact mul_le_mul_of_nonneg_right hmain
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hS0 i) _)
  · -- degenerate case: some factor vanishes
    push Not at hSpos
    obtain ⟨i, hi⟩ := hSpos
    have hSi : S i = 0 := le_antisymm hi (hS0 i)
    have hsum0 : ∑ l, e i l ^ N = 0 := by
      have := (Real.rpow_eq_zero_iff_of_nonneg
        (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (he0 i l) N)).1 hSi
      exact this.1
    have hel : ∀ l, e i l = 0 := fun l => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun l _ => Real.rpow_nonneg (he0 i l) N)).1 hsum0 l (Finset.mem_univ l)
      exact ((Real.rpow_eq_zero_iff_of_nonneg (he0 i l)).1 h1).1
    have hbi : b i ≠ 0 := by
      intro h
      obtain ⟨l⟩ := hι
      have := hel l
      simp [e, h] at this
    have hbpos : 0 < b i := lt_of_le_of_ne (hb i) (Ne.symm hbi)
    have hR0 : realPower (B i) (b i) = 0 := by
      rw [hF2 i]
      have : (fun l => ((e i l ^ b i : ℝ) : ℂ)) = 0 := by
        funext l; rw [hel l, Real.zero_rpow hbi]; simp
      rw [this]; simp
    have hprod0 : (List.ofFn (fun i : Fin r => A i * realPower (B i) (b i))).prod = 0 := by
      apply List.prod_eq_zero
      rw [List.mem_ofFn]
      exact ⟨i, by simp [hR0]⟩
    rw [hprod0, Matrix.trace_zero, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hS0 i) _)
