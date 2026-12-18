-- Prove2me | solution 1 for DimFreeShadow.corollary_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:52:35.506968+00:00
-- url     : https://prove2.me/submissions/2ebafb74-4f78-4acd-8e5b-948bbfe38ecb

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_76.hex_65.Def_DimFreeShadow_IsShadowStrategy
import Theorems.hex_c0.hex_4b.Thm_DimFreeShadow_lemma_5_6

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder MatrixOrder
open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)

namespace CA

section Gen
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

def tprodG (A : ι → Matrix D D ℂ) : Matrix (ι → D) (ι → D) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprodG_mul (A B : ι → Matrix D D ℂ) :
    tprodG A * tprodG B = tprodG (fun i => A i * B i) := by
  ext x z
  simp only [tprodG, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : D) => A i (x i) b * B i b (z i))]

theorem tprodG_conjTranspose (A : ι → Matrix D D ℂ) :
    (tprodG A)ᴴ = tprodG (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprodG, conjTranspose_apply, star_prod]

theorem tprodG_posSemidef (A : ι → Matrix D D ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprodG A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix D D ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprodG A = (tprodG B)ᴴ * tprodG B := by
    rw [tprodG_conjTranspose, tprodG_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprodG (A : ι → Matrix D D ℂ) : (tprodG A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprodG]
  exact (Fintype.prod_sum (fun i (a : D) => A i a a)).symm

theorem sum_tprodG {O : Type} [Fintype O] (E : ι → O → Matrix D D ℂ) :
    ∑ z : ι → O, tprodG (fun i => E i (z i)) = tprodG (fun i => ∑ o, E i o) := by
  ext x y
  simp only [Matrix.sum_apply, tprodG]
  exact (Fintype.prod_sum (fun i (o : O) => E i o (x i) (y i))).symm

theorem tprodG_one : tprodG (fun _ : ι => (1 : Matrix D D ℂ)) = 1 := by
  ext x y
  simp only [tprodG, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push_neg at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Gen

section Block
variable {d : Type} [Fintype d] [DecidableEq d]

/-- `(ℂ^d)^{⊗RK}` as `R` blocks of `K` copies. -/
def blockEquiv (R K : ℕ) : (Fin (R * K) → d) ≃ (Fin R → (Fin K → d)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl d)).trans (Equiv.curry (Fin R) (Fin K) d)

theorem blockEquiv_apply (R K : ℕ) (x : Fin (R * K) → d) (r : Fin R) (j : Fin K) :
    blockEquiv R K x r j = x (finProdFinEquiv (r, j)) := by
  simp [blockEquiv, Equiv.arrowCongr, Equiv.curry]

theorem tensorPow_block (ρ : Matrix d d ℂ) (R K : ℕ) :
    tensorPow ρ (R * K) =
      (tprodG (fun _ : Fin R => tensorPow ρ K)).submatrix (blockEquiv R K) (blockEquiv R K) := by
  ext x y
  simp only [submatrix_apply, tprodG, blockEquiv_apply]
  show ∏ i, ρ (x i) (y i) = ∏ r, ∏ j, ρ (x (finProdFinEquiv (r, j))) (y (finProdFinEquiv (r, j)))
  rw [← Fintype.prod_prod_type' (fun r j => ρ (x (finProdFinEquiv (r, j))) (y (finProdFinEquiv (r, j))))]
  exact (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm

end Block




end CA

namespace C57

open CA

/-- Hoeffding's lemma for a `[0,1]`-valued function under a finite law. -/
theorem finite_hoeffding_lemma {W : Type} [Fintype W] (P : W → ℝ) (hP0 : ∀ w, 0 ≤ P w)
    (hP1 : ∑ w, P w = 1) (f : W → ℝ) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (t : ℝ) (ht : 0 < t) :
    ∑ w, P w * Real.exp (t * (f w - ∑ v, P v * f v)) ≤ Real.exp (t ^ 2 / 8) := by
  classical
  letI : MeasurableSpace W := ⊤
  haveI : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
  set m := ∑ v, P v * f v with hm
  let μ : Measure W := ∑ w, ENNReal.ofReal (P w) • Measure.dirac w
  have hint : ∀ g : W → ℝ, ∫ ω, g ω ∂μ = ∑ w, P w * g w := by
    intro g
    have hi : ∀ w ∈ (Finset.univ : Finset W),
        Integrable g (ENNReal.ofReal (P w) • Measure.dirac w) := fun w _ =>
      (Integrable.of_finite (μ := Measure.dirac w)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finset_sum_measure hi]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hP0 w), smul_eq_mul]
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hP0 w), hP1, ENNReal.ofReal_one]
  let X : W → ℝ := fun w => f w - m
  have hmX : AEMeasurable X μ := (measurable_of_countable X).aemeasurable
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun v _ => mul_nonneg (hP0 v) (hf v).1)
  have hm1 : m ≤ 1 := by
    rw [hm, ← hP1]
    exact Finset.sum_le_sum (fun v _ => by nlinarith [hP0 v, (hf v).2])
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-m) (1 - m) := by
    refine ae_of_all _ (fun ω => ?_)
    simp only [X, Set.mem_Icc]
    constructor <;> linarith [(hf ω).1, (hf ω).2]
  have hc : ∫ ω, X ω ∂μ = 0 := by
    rw [hint]
    simp only [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
    rw [← hm]; ring
  have key := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hmX hb hc ht
  have hmgf : mgf X μ t = ∑ w, P w * Real.exp (t * (f w - m)) := by
    unfold mgf
    rw [hint]
  rw [hmgf] at key
  have hnorm : ((‖(1 - m) - -m‖₊ : NNReal) : ℝ) = 1 := by
    rw [show (1 - m) - -m = (1 : ℝ) by ring]
    simp
  rw [hnorm] at key
  calc ∑ w, P w * Real.exp (t * (f w - m)) ≤ Real.exp ((1 / 2) ^ 2 * t ^ 2 / 2) := key
    _ = Real.exp (t ^ 2 / 8) := by congr 1; ring

/-- Hoeffding's inequality for `r` i.i.d. `[0,1]`-valued draws from a finite law. -/
theorem finite_hoeffding {W : Type} [Fintype W] [DecidableEq W] (P : W → ℝ) (hP0 : ∀ w, 0 ≤ P w)
    (hP1 : ∑ w, P w = 1) (f : W → ℝ) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    (s : ℝ) (hs : 0 < s) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin r → W =>
        (∑ v, P v * f v) + s ≤ (r : ℝ)⁻¹ * ∑ l, f (z l)), ∏ l, P (z l) ≤
      Real.exp (-2 * r * s ^ 2) := by
  classical
  set m := ∑ v, P v * f v with hm
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set lam := 4 * s with hlam
  have hlam0 : 0 < lam := by linarith
  -- Chernoff: indicator ≤ exponential
  have hpt : ∀ z : Fin r → W, (if m + s ≤ (r : ℝ)⁻¹ * ∑ l, f (z l) then ∏ l, P (z l) else 0) ≤
      ∏ l, (P (z l) * Real.exp (lam * (f (z l) - m - s))) := by
    intro z
    rw [Finset.prod_mul_distrib]
    have hnn : 0 ≤ ∏ l, P (z l) := Finset.prod_nonneg (fun l _ => hP0 _)
    have hexp : 0 ≤ ∏ l, Real.exp (lam * (f (z l) - m - s)) :=
      Finset.prod_nonneg (fun l _ => (Real.exp_pos _).le)
    split_ifs with h
    · have hge : 1 ≤ ∏ l, Real.exp (lam * (f (z l) - m - s)) := by
        rw [← Real.exp_sum]
        apply Real.one_le_exp
        rw [← Finset.mul_sum]
        apply mul_nonneg hlam0.le
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [le_inv_mul_iff₀ hrpos] at h
        linarith
      calc ∏ l, P (z l) = (∏ l, P (z l)) * 1 := (mul_one _).symm
        _ ≤ (∏ l, P (z l)) * ∏ l, Real.exp (lam * (f (z l) - m - s)) :=
            mul_le_mul_of_nonneg_left hge hnn
    · exact mul_nonneg hnn hexp
  calc ∑ z ∈ Finset.univ.filter (fun z : Fin r → W => m + s ≤ (r : ℝ)⁻¹ * ∑ l, f (z l)), ∏ l, P (z l)
      = ∑ z : Fin r → W, (if m + s ≤ (r : ℝ)⁻¹ * ∑ l, f (z l) then ∏ l, P (z l) else 0) :=
        Finset.sum_filter _ _
    _ ≤ ∑ z : Fin r → W, ∏ l, (P (z l) * Real.exp (lam * (f (z l) - m - s))) :=
        Finset.sum_le_sum (fun z _ => hpt z)
    _ = ∏ l : Fin r, ∑ w, P w * Real.exp (lam * (f w - m - s)) :=
        (Fintype.prod_sum (fun (l : Fin r) (w : W) => P w * Real.exp (lam * (f w - m - s)))).symm
    _ = ∏ l : Fin r, (Real.exp (-(lam * s)) * ∑ w, P w * Real.exp (lam * (f w - m))) := by
        refine Finset.prod_congr rfl (fun l _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [show lam * (f w - m - s) = -(lam * s) + lam * (f w - m) by ring, Real.exp_add]
        ring
    _ ≤ ∏ l : Fin r, (Real.exp (-(lam * s)) * Real.exp (lam ^ 2 / 8)) := by
        apply Finset.prod_le_prod
        · intro l _
          exact mul_nonneg (Real.exp_pos _).le
            (Finset.sum_nonneg (fun w _ => mul_nonneg (hP0 w) (Real.exp_pos _).le))
        · intro l _
          exact mul_le_mul_of_nonneg_left (finite_hoeffding_lemma P hP0 hP1 f hf lam hlam0)
            (Real.exp_pos _).le
    _ = Real.exp (-2 * r * s ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        rw [hlam]; ring


theorem trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (M P : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem tensorPow_psd {d : Type} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef)
    (n : ℕ) : (tensorPow ρ n).PosSemidef :=
  tprodG_posSemidef (fun _ : Fin n => ρ) (fun _ => hρ)

theorem trace_tensorPow' {d : Type} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) (n : ℕ) :
    (tensorPow ρ n).trace = ρ.trace ^ n := by
  have := trace_tprodG (fun _ : Fin n => ρ)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem gridValue_mem {M : ℕ} {ϵ : ℝ} (z : Grid M ϵ) (j : Fin M) :
    0 ≤ gridValue z j ∧ gridValue z j ≤ 1 := by
  unfold gridValue
  refine ⟨by positivity, ?_⟩
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.lt_succ_iff.mp (z j).2

end C57

open C57 CA in
theorem solution :
    ∃ C : ℝ, ∀ (d : Type) [Fintype d] [DecidableEq d] (M : ℕ), 1 ≤ M →
      ∀ E : Fin M → Matrix d d ℂ, (∀ j, QAlgorithms.IsEffect (E j)) →
      ∀ ϵ δ : ℝ, 0 < ϵ → ϵ < 1 → 0 < δ → δ < 1 →
        ∃ T : ℕ, (T : ℝ) ≤ C * ϵ⁻¹ ^ 4 * Real.log (2 * M) * Real.log (2 * M / δ) ∧
          ∃ (Z : Type) (_ : Fintype Z) (Nz : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
            (g : Z → Fin M → ℝ), IsShadowStrategy E Nz g ϵ δ := by
  classical
  obtain ⟨C₀, hC₀⟩ := DimFreeShadow.lemma_5_6
  set C := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ⟨4 * (4 * C + 2), ?_⟩
  intro d _ _ M hM E hE ϵ δ hϵ hϵ1 hδ hδ1
  set ϵ' := ϵ / 2 with hϵ'
  have hϵ'0 : 0 < ϵ' := by positivity
  have hϵ'1 : ϵ' < 1 := by linarith
  obtain ⟨Nz1, hPOVM1, hbias⟩ := hC₀ C (le_max_left _ _) d M hM E hE ϵ' hϵ'0 hϵ'1
  let N₁ := ⌈C * Real.log (2 * M) / ϵ' ^ 2⌉₊
  have hN₁ : N₁ = ⌈C * Real.log (2 * M) / ϵ' ^ 2⌉₊ := rfl
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2h : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have ha : Real.log 2 ≤ Real.log (2 * M) := Real.log_le_log (by norm_num) (by linarith)
  have h2Mδ : 2 < 2 * M / δ := by rw [lt_div_iff₀ hδ]; nlinarith
  have hb : Real.log 2 ≤ Real.log (2 * M / δ) := Real.log_le_log (by norm_num) h2Mδ.le
  set r := ⌈2 * Real.log (2 * M / δ) / ϵ ^ 2⌉₊ with hr
  have hϵ2 : 0 < ϵ ^ 2 := by positivity
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h
      have : 0 < 2 * Real.log (2 * M / δ) / ϵ ^ 2 := by
        apply div_pos _ hϵ2; linarith
      linarith)
  refine ⟨r * N₁, ?_, Fin r → Grid M ϵ', inferInstance,
    fun z => (tprodG (fun l : Fin r => Nz1 (z l))).submatrix (blockEquiv r N₁) (blockEquiv r N₁),
    fun z j => (r : ℝ)⁻¹ * ∑ l, gridValue (z l) j, ?_⟩
  · -- copy count
    have hϵsq : ϵ ^ 2 < 1 := by nlinarith
    have hN1le : (N₁ : ℝ) ≤ (4 * C + 2) * Real.log (2 * M) / ϵ ^ 2 := by
      have h1 : (N₁ : ℝ) < C * Real.log (2 * M) / ϵ' ^ 2 + 1 := by
        rw [hN₁]; exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      have h2 : C * Real.log (2 * M) / ϵ' ^ 2 = 4 * C * Real.log (2 * M) / ϵ ^ 2 := by
        rw [hϵ']; field_simp; ring
      have h3 : (1 : ℝ) ≤ 2 * Real.log (2 * M) / ϵ ^ 2 := by
        rw [le_div_iff₀ hϵ2]; nlinarith
      rw [h2] at h1
      have : (4 * C + 2) * Real.log (2 * M) / ϵ ^ 2 = 4 * C * Real.log (2 * M) / ϵ ^ 2 +
          2 * Real.log (2 * M) / ϵ ^ 2 := by ring
      linarith
    have hrle : (r : ℝ) ≤ 4 * Real.log (2 * M / δ) / ϵ ^ 2 := by
      have h1 : (r : ℝ) < 2 * Real.log (2 * M / δ) / ϵ ^ 2 + 1 := by
        rw [hr]; exact Nat.ceil_lt_add_one (by apply div_nonneg _ hϵ2.le; linarith)
      have h3 : (1 : ℝ) ≤ 2 * Real.log (2 * M / δ) / ϵ ^ 2 := by
        rw [le_div_iff₀ hϵ2]; nlinarith
      have : 4 * Real.log (2 * M / δ) / ϵ ^ 2 = 2 * Real.log (2 * M / δ) / ϵ ^ 2 +
          2 * Real.log (2 * M / δ) / ϵ ^ 2 := by ring
      linarith
    push_cast
    calc (r : ℝ) * N₁ ≤ (4 * Real.log (2 * M / δ) / ϵ ^ 2) * ((4 * C + 2) * Real.log (2 * M) / ϵ ^ 2) :=
          mul_le_mul hrle hN1le (Nat.cast_nonneg _) (by apply div_nonneg _ hϵ2.le; linarith)
      _ = 4 * (4 * C + 2) * ϵ⁻¹ ^ 4 * Real.log (2 * M) * Real.log (2 * M / δ) := by
          field_simp
  · refine ⟨⟨fun z => ?_, ?_⟩, fun z j => ?_, fun ρ hρ => ?_⟩
    · exact (tprodG_posSemidef _ (fun l => hPOVM1.1 (z l))).submatrix _
    · have hs : ∑ z : Fin r → Grid M ϵ',
          (tprodG (fun l : Fin r => Nz1 (z l))).submatrix (blockEquiv r N₁) (blockEquiv r N₁) =
          (∑ z : Fin r → Grid M ϵ', tprodG (fun l : Fin r => Nz1 (z l))).submatrix
            (blockEquiv r N₁) (blockEquiv r N₁) := by
        ext a b; simp [Matrix.sum_apply]
      rw [hs, sum_tprodG]
      have h1 : (fun l : Fin r => ∑ o, Nz1 o) = fun _ => 1 := funext (fun _ => hPOVM1.2)
      rw [h1, tprodG_one, submatrix_one_equiv]
    · have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hs0 : 0 ≤ ∑ l, gridValue (z l) j := Finset.sum_nonneg (fun l _ => (gridValue_mem _ _).1)
      have hs1 : ∑ l, gridValue (z l) j ≤ r := by
        calc ∑ l, gridValue (z l) j ≤ ∑ l : Fin r, (1 : ℝ) := Finset.sum_le_sum (fun l _ => (gridValue_mem _ _).2)
          _ = r := by simp
      refine ⟨mul_nonneg (inv_nonneg.mpr hrpos.le) hs0, ?_⟩
      calc (r : ℝ)⁻¹ * ∑ l, gridValue (z l) j ≤ (r : ℝ)⁻¹ * r := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hrpos.le)
        _ = 1 := inv_mul_cancel₀ hrpos.ne'
    · -- failure probability
      set P : Grid M ϵ' → ℝ := fun w => (Nz1 w * tensorPow ρ N₁).trace.re with hPdef
      have hR : (tensorPow ρ N₁).PosSemidef := tensorPow_psd ρ hρ.1 N₁
      have hPc : ∀ w, (Nz1 w * tensorPow ρ N₁).trace = ((P w : ℝ) : ℂ) := by
        intro w
        have h := Complex.nonneg_iff.mp (trace_mul_psd_nonneg _ _ (hPOVM1.1 w) hR)
        apply Complex.ext
        · simp [hPdef]
        · simp only [Complex.ofReal_im]; exact h.2.symm
      have hP0 : ∀ w, 0 ≤ P w := fun w =>
        (Complex.nonneg_iff.mp (trace_mul_psd_nonneg _ _ (hPOVM1.1 w) hR)).1
      have hP1 : ∑ w, P w = 1 := by
        have : ∑ w, (Nz1 w * tensorPow ρ N₁).trace = 1 := by
          rw [← Matrix.trace_sum, ← Finset.sum_mul, hPOVM1.2, Matrix.one_mul, trace_tensorPow', hρ.2,
            one_pow]
        have h2 := congrArg Complex.re this
        rw [Complex.re_sum] at h2
        simpa [hPdef] using h2
      -- trace of the block POVM
      have htr : ∀ z : Fin r → Grid M ϵ',
          (((tprodG (fun l : Fin r => Nz1 (z l))).submatrix (blockEquiv r N₁) (blockEquiv r N₁)) *
            tensorPow ρ (r * N₁)).trace.re = ∏ l, P (z l) := by
        intro z
        rw [tensorPow_block, submatrix_mul_equiv, tprodG_mul]
        have h1 : ((tprodG (fun l : Fin r => Nz1 (z l) * tensorPow ρ N₁)).submatrix
            (blockEquiv r N₁) (blockEquiv r N₁)).trace =
            (tprodG (fun l : Fin r => Nz1 (z l) * tensorPow ρ N₁)).trace := by
          simp only [Matrix.trace, diag_apply, submatrix_apply]
          exact Equiv.sum_comp (blockEquiv r N₁)
            (fun i => (tprodG (fun l : Fin r => Nz1 (z l) * tensorPow ρ N₁)) i i)
        rw [h1, trace_tprodG]
        simp_rw [hPc]
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
      unfold failureProb
      simp_rw [htr]
      -- union bound and Hoeffding for each observable
      have hj : ∀ j : Fin M, ∑ z ∈ Finset.univ.filter (fun z : Fin r → Grid M ϵ' =>
            ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j - (E j * ρ).trace.re|), ∏ l, P (z l) ≤
          2 * Real.exp (-2 * r * (ϵ / 2) ^ 2) := by
        intro j
        set f : Grid M ϵ' → ℝ := fun w => gridValue w j with hf
        have hfm : ∀ w, 0 ≤ f w ∧ f w ≤ 1 := fun w => gridValue_mem w j
        set μ := ∑ v, P v * f v with hμ
        have hbj : |(E j * ρ).trace.re - μ| ≤ ϵ / 2 := by
          have := hbias ρ hρ j
          have e : ∑ z, gridValue z j * (Nz1 z * tensorPow ρ N₁).trace.re = μ := by
            rw [hμ]; refine Finset.sum_congr rfl (fun w _ => ?_); simp [hf, hPdef, mul_comm]
          rw [e] at this
          exact this
        have hup := finite_hoeffding P hP0 hP1 f hfm r hr1 (ϵ / 2) (by positivity)
        have hlo := finite_hoeffding P hP0 hP1 (fun w => 1 - f w)
          (fun w => ⟨by linarith [(hfm w).2], by linarith [(hfm w).1]⟩) r hr1 (ϵ / 2) (by positivity)
        have hμ' : ∑ v, P v * (1 - f v) = 1 - μ := by
          rw [hμ]; simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hP1]
        rw [hμ'] at hlo
        have hmean' : ∀ z : Fin r → Grid M ϵ', (r : ℝ)⁻¹ * ∑ l, (1 - f (z l)) =
            1 - (r : ℝ)⁻¹ * ∑ l, f (z l) := by
          intro z
          have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp
        simp_rw [hmean'] at hlo
        have hsub : ∀ z : Fin r → Grid M ϵ', (if ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j - (E j * ρ).trace.re|
              then ∏ l, P (z l) else 0) ≤
            (if μ + ϵ / 2 ≤ (r : ℝ)⁻¹ * ∑ l, f (z l) then ∏ l, P (z l) else 0) +
            (if 1 - μ + ϵ / 2 ≤ 1 - (r : ℝ)⁻¹ * ∑ l, f (z l) then ∏ l, P (z l) else 0) := by
          intro z
          have hnn : 0 ≤ ∏ l, P (z l) := Finset.prod_nonneg (fun l _ => hP0 _)
          have hb2 := abs_le.mp hbj
          by_cases h : ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j - (E j * ρ).trace.re|
          · rw [if_pos h]
            rcases lt_abs.mp h with h1 | h1
            · rw [if_pos (by simp only [hf]; linarith)]
              split_ifs <;> linarith
            · rw [if_pos (show 1 - μ + ϵ / 2 ≤ 1 - (r : ℝ)⁻¹ * ∑ l, f (z l) by simp only [hf]; linarith)]
              split_ifs <;> linarith
          · rw [if_neg h]
            split_ifs <;> linarith
        calc ∑ z ∈ Finset.univ.filter (fun z : Fin r → Grid M ϵ' =>
              ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j - (E j * ρ).trace.re|), ∏ l, P (z l)
            ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin r → Grid M ϵ' =>
                μ + ϵ / 2 ≤ (r : ℝ)⁻¹ * ∑ l, f (z l)), ∏ l, P (z l) +
              ∑ z ∈ Finset.univ.filter (fun z : Fin r → Grid M ϵ' =>
                1 - μ + ϵ / 2 ≤ 1 - (r : ℝ)⁻¹ * ∑ l, f (z l)), ∏ l, P (z l) := by
              rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum (fun z _ => hsub z)
          _ ≤ 2 * Real.exp (-2 * r * (ϵ / 2) ^ 2) := by linarith
      calc ∑ z ∈ Finset.univ.filter (fun z : Fin r → Grid M ϵ' =>
            ∃ j, ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j - (E j * ρ).trace.re|), ∏ l, P (z l)
          ≤ ∑ j : Fin M, ∑ z ∈ Finset.univ.filter (fun z : Fin r → Grid M ϵ' =>
              ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j - (E j * ρ).trace.re|), ∏ l, P (z l) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum (fun z _ => ?_)
            have hnn : 0 ≤ ∏ l, P (z l) := Finset.prod_nonneg (fun l _ => hP0 _)
            split_ifs with h
            · obtain ⟨j0, hj0⟩ := h
              calc ∏ l, P (z l) = (if ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j0 - (E j0 * ρ).trace.re|
                    then ∏ l, P (z l) else 0) := (if_pos hj0).symm
                _ ≤ ∑ j, (if ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j - (E j * ρ).trace.re|
                    then ∏ l, P (z l) else 0) :=
                  Finset.single_le_sum (f := fun j => (if ϵ < |(r : ℝ)⁻¹ * ∑ l, gridValue (z l) j -
                    (E j * ρ).trace.re| then ∏ l, P (z l) else 0))
                    (fun j _ => by split_ifs <;> simp [hnn]) (Finset.mem_univ j0)
            · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hnn])
        _ ≤ ∑ j : Fin M, 2 * Real.exp (-2 * r * (ϵ / 2) ^ 2) := Finset.sum_le_sum (fun j _ => hj j)
        _ ≤ δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hrge : 2 * Real.log (2 * M / δ) / ϵ ^ 2 ≤ r := by rw [hr]; exact Nat.le_ceil _
            have hexp : Real.exp (-2 * r * (ϵ / 2) ^ 2) ≤ δ / (2 * M) := by
              have h1 : -2 * (r : ℝ) * (ϵ / 2) ^ 2 ≤ Real.log (δ / (2 * M)) := by
                have hMpos' : (0 : ℝ) < 2 * M := by linarith
                have hl1 : Real.log (2 * M / δ) = Real.log (2 * M) - Real.log δ :=
                  Real.log_div hMpos'.ne' hδ.ne'
                have hl2 : Real.log (δ / (2 * M)) = Real.log δ - Real.log (2 * M) :=
                  Real.log_div hδ.ne' hMpos'.ne'
                rw [hl2]
                rw [div_le_iff₀ hϵ2, hl1] at hrge
                nlinarith
              calc Real.exp (-2 * r * (ϵ / 2) ^ 2) ≤ Real.exp (Real.log (δ / (2 * M))) :=
                    Real.exp_le_exp.mpr h1
                _ = δ / (2 * M) := Real.exp_log (by positivity)
            have hMpos : (0 : ℝ) < M := by linarith
            calc (M : ℝ) * (2 * Real.exp (-2 * r * (ϵ / 2) ^ 2)) ≤ M * (2 * (δ / (2 * M))) := by
                  apply mul_le_mul_of_nonneg_left _ hMpos.le; linarith
              _ = δ := by field_simp
