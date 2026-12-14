-- Prove2me | solution 1 for PassiveIndexing.PriceEfficiency.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:30:43.046996+00:00
-- url     : https://prove2.me/submissions/34ae653a-1ee3-465c-845f-976513142708

import Mathlib
import Definitions.hex_8e.hex_bc.Def_PassiveIndexing_PriceEfficiency_Model

open Matrix
open PassiveIndexing.PriceEfficiency

namespace P2M_512d6016

lemma transpose_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) : Mᵀ = M := by
  have h := hM.1
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

lemma symm_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_eq M hM, dotProduct_comm]

lemma quad_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa using hM.posSemidef.dotProduct_mulVec_nonneg x

lemma quad_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (x : Fin n → ℝ)
    (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa using hM.dotProduct_mulVec_pos hx

lemma Syy_eq {n : ℕ} (m : ℕ) (Svv See : Matrix (Fin n) (Fin n) ℝ) (N : ℝ) :
    Syy m Svv See N = fromBlocks (Svv + N⁻¹ • See)
      (Matrix.of fun i (_ : Unit) => (Svv *ᵥ marketPortfolio n) i)
      (Matrix.of fun (_ : Unit) j => (marketPortfolio n ᵥ* Svv) j)
      (Matrix.of fun (_ : Unit) (_ : Unit) =>
        (m : ℝ) * (marketPortfolio n ⬝ᵥ (Svv *ᵥ gvec m Svv See))) := rfl

lemma Svy_eq {n : ℕ} (m : ℕ) (Svv See : Matrix (Fin n) (Fin n) ℝ) :
    Svy m Svv See = fromCols Svv
      (Matrix.of fun i (_ : Unit) => (m : ℝ) * (Svv *ᵥ gvec m Svv See) i) := rfl

lemma col_mulVec {n : ℕ} (v : Fin n → ℝ) (b : ℝ) :
    (of fun i (_ : Unit) => v i) *ᵥ (fun _ => b) = b • v := by
  funext i; simp [mulVec, dotProduct, mul_comm]

lemma row_mulVec {n : ℕ} (v a : Fin n → ℝ) :
    (of fun (_ : Unit) j => v j) *ᵥ a = fun _ => v ⬝ᵥ a := by
  funext u; simp [mulVec, dotProduct]

lemma scal_mulVec (d b : ℝ) :
    (of fun (_ : Unit) (_ : Unit) => d) *ᵥ (fun _ => b) = fun _ => d * b := by
  funext u; simp [mulVec, dotProduct]

lemma unit_dot (b e : ℝ) : (fun (_ : Unit) => b) ⬝ᵥ (fun _ => e) = b * e := by
  simp [dotProduct]

/-- The quadratic form of `Syy` on `Sum.elim a (fun _ => b)`. -/
lemma quad_Syy {n : ℕ} (m : ℕ) (Svv See : Matrix (Fin n) (Fin n) ℝ) (N : ℝ)
    (a : Fin n → ℝ) (b : ℝ) :
    Sum.elim a (fun _ => b) ⬝ᵥ (Syy m Svv See N *ᵥ Sum.elim a (fun _ => b)) =
      a ⬝ᵥ (Svv *ᵥ a) + N⁻¹ * (a ⬝ᵥ (See *ᵥ a)) + b * (a ⬝ᵥ (Svv *ᵥ marketPortfolio n))
        + b * ((marketPortfolio n ᵥ* Svv) ⬝ᵥ a)
        + b * b * ((m : ℝ) * (marketPortfolio n ⬝ᵥ (Svv *ᵥ gvec m Svv See))) := by
  rw [Syy_eq, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [col_mulVec, row_mulVec, scal_mulVec, unit_dot, unit_dot, dotProduct_smul, smul_eq_mul]
  ring

lemma Syy_pos {n : ℕ} (m : ℕ) (Svv See : Matrix (Fin n) (Fin n) ℝ)
    (hSvv : Svv.PosDef) (hSee : See.PosDef) (N : ℝ) (hNpos : 0 < N) (hNlt : N < m)
    (hn : 0 < n) (w : Fin n ⊕ Unit → ℝ) (hw : w ≠ 0) :
    0 < w ⬝ᵥ (Syy m Svv See N *ᵥ w) := by
  set a : Fin n → ℝ := w ∘ Sum.inl with ha
  set b : ℝ := w (Sum.inr ()) with hb
  have hw' : w = Sum.elim a (fun _ => b) := by
    funext j
    cases j with
    | inl i => rfl
    | inr u => cases u; rfl
  rw [hw', quad_Syy]
  set g := gvec m Svv See with hg_def
  set u := Svv *ᵥ marketPortfolio n with hu
  have hm : (0:ℝ) < m := lt_trans hNpos hNlt
  have hKpd : ((m : ℝ) • Svv + See).PosDef := (hSvv.smul hm).add hSee
  have hK : ((m : ℝ) • Svv + See) *ᵥ g = u := by
    rw [hg_def]; unfold gvec
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hKpd.isUnit), one_mulVec]
  have hK' : (m : ℝ) • (Svv *ᵥ g) + See *ᵥ g = u := by
    rw [← hK, add_mulVec, smul_mulVec]
  have h1 : g ⬝ᵥ (Svv *ᵥ a) = a ⬝ᵥ (Svv *ᵥ g) := symm_form Svv hSvv g a
  have h2 : g ⬝ᵥ (See *ᵥ a) = a ⬝ᵥ (See *ᵥ g) := symm_form See hSee g a
  have h3 : (m:ℝ) * (a ⬝ᵥ (Svv *ᵥ g)) + a ⬝ᵥ (See *ᵥ g) = a ⬝ᵥ u := by
    rw [← hK', dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h4 : (m:ℝ) * (g ⬝ᵥ (Svv *ᵥ g)) + g ⬝ᵥ (See *ᵥ g) = g ⬝ᵥ u := by
    rw [← hK', dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h5 : (marketPortfolio n ᵥ* Svv) ⬝ᵥ a = a ⬝ᵥ u := by
    rw [← dotProduct_mulVec, symm_form Svv hSvv]
  have h6 : marketPortfolio n ⬝ᵥ (Svv *ᵥ g) = g ⬝ᵥ u := symm_form Svv hSvv _ _
  have hN' : N⁻¹ * N = 1 := inv_mul_cancel₀ hNpos.ne'
  have hdecomp : a ⬝ᵥ (Svv *ᵥ a) + N⁻¹ * (a ⬝ᵥ (See *ᵥ a)) + b * (a ⬝ᵥ u)
        + b * ((marketPortfolio n ᵥ* Svv) ⬝ᵥ a)
        + b * b * ((m : ℝ) * (marketPortfolio n ⬝ᵥ (Svv *ᵥ g))) =
      (a + (b * m) • g) ⬝ᵥ (Svv *ᵥ (a + (b * m) • g))
        + N⁻¹ * ((a + (b * N) • g) ⬝ᵥ (See *ᵥ (a + (b * N) • g)))
        + b ^ 2 * (m - N) * (g ⬝ᵥ (See *ᵥ g)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [h5, h6]
    linear_combination (-(b * (a ⬝ᵥ (See *ᵥ g))) - b * (g ⬝ᵥ (See *ᵥ a))
        - b ^ 2 * N * (g ⬝ᵥ (See *ᵥ g))) * hN'
      - (b * m) * h1 - b * h2 - 2 * b * h3 - b ^ 2 * m * h4
  rw [hdecomp]
  have hg0 : g ≠ 0 := by
    intro hg0
    have hu0 : u = 0 := by rw [← hK, hg0, mulVec_zero]
    have hinj := mulVec_injective_iff_isUnit.mpr hSvv.isUnit
    have h1' : marketPortfolio n = 0 := hinj (by rw [mulVec_zero]; exact hu0)
    have := congrFun h1' ⟨0, hn⟩
    simp [marketPortfolio] at this
  have hq := mul_nonneg (inv_nonneg.mpr hNpos.le) (quad_nonneg See hSee (a + (b * N) • g))
  by_cases hb0 : b = 0
  · have ha0 : a ≠ 0 := by
      intro h; apply hw; rw [hw', h, hb0]; funext j; cases j <;> rfl
    have hp := quad_pos Svv hSvv a ha0
    simp only [hb0, zero_mul, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at hq ⊢
    linarith
  · have hgpos := quad_pos See hSee g hg0
    have hp := quad_nonneg Svv hSvv (a + (b * m) • g)
    have : 0 < b ^ 2 * (m - N) * (g ⬝ᵥ (See *ᵥ g)) := by
      apply mul_pos (mul_pos (by positivity) (by linarith)) hgpos
    linarith

lemma Syy_isUnit_det {n : ℕ} (m : ℕ) (Svv See : Matrix (Fin n) (Fin n) ℝ)
    (hSvv : Svv.PosDef) (hSee : See.PosDef) (N : ℝ) (hNpos : 0 < N) (hNlt : N < m)
    (hn : 0 < n) : IsUnit (Syy m Svv See N).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro w1 w2 h
  by_contra hne
  have hw : w1 - w2 ≠ 0 := sub_ne_zero.mpr hne
  have h0 : Syy m Svv See N *ᵥ (w1 - w2) = 0 := by
    rw [mulVec_sub]; exact sub_eq_zero.mpr h
  have := Syy_pos m Svv See hSvv hSee N hNpos hNlt hn (w1 - w2) hw
  rw [h0, dotProduct_zero] at this
  exact lt_irrefl _ this

end P2M_512d6016

open P2M_512d6016 in
theorem solution {n : ℕ} (m : ℕ)
    (Svv See : Matrix (Fin n) (Fin n) ℝ)
    (hSvv : Svv.PosDef) (hSee : See.PosDef)
    (N : ℝ) (hNpos : 0 < N) (hNlt : N < m)
    (x : Fin n → ℝ) :
    ((∃ c : ℝ, x = c • marketPortfolio n) ↔
      x = qCoef m Svv See x N • marketPortfolio n) ∧
    (x = qCoef m Svv See x N • marketPortfolio n ↔
      thetaVec m Svv See x N = 0) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hx : ∀ c : ℝ, x = c • marketPortfolio 0 := fun c => funext fun i => i.elim0
    have hθ : thetaVec m Svv See x N = 0 := funext fun i => i.elim0
    exact ⟨⟨fun _ => hx _, fun _ => ⟨0, hx 0⟩⟩, ⟨fun _ => hθ, fun _ => hx _⟩⟩
  have hdet := Syy_isUnit_det m Svv See hSvv hSee N hNpos hNlt hn
  have huniq : ∀ r : Fin n ⊕ Unit → ℝ, r ᵥ* Syy m Svv See N = x ᵥ* Svy m Svv See →
      rowCoef m Svv See x N = r := by
    intro r hr
    unfold rowCoef
    rw [← hr, vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one]
  have hexist : rowCoef m Svv See x N ᵥ* Syy m Svv See N = x ᵥ* Svy m Svv See := by
    unfold rowCoef
    rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
  have hi : ∀ c : ℝ, x = c • marketPortfolio n →
      rowCoef m Svv See x N = Sum.elim (0 : Fin n → ℝ) (fun _ : Unit => c) := by
    intro c hc
    apply huniq
    rw [Syy_eq, Svy_eq, vecMul_fromBlocks, vecMul_fromCols, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_vecMul, zero_vecMul, zero_add, zero_add, hc]
    congr 1
    · funext j
      simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
    · funext u
      simp [vecMul, dotProduct, marketPortfolio, Finset.mul_sum]
  have hii : thetaVec m Svv See x N = 0 → x = qCoef m Svv See x N • marketPortfolio n := by
    intro hθ
    have hr : rowCoef m Svv See x N = Sum.elim (0 : Fin n → ℝ) (fun _ : Unit => qCoef m Svv See x N) := by
      funext j
      cases j with
      | inl i => exact congrFun hθ i
      | inr u => cases u; rfl
    rw [hr, Syy_eq, Svy_eq, vecMul_fromBlocks, vecMul_fromCols, Sum.elim_comp_inl,
      Sum.elim_comp_inr, zero_vecMul, zero_vecMul, zero_add, zero_add] at hexist
    have hcomp := congrArg (fun f => f ∘ Sum.inl) hexist
    simp only [Sum.elim_comp_inl] at hcomp
    have hinj := vecMul_injective_iff_isUnit.mpr hSvv.isUnit
    apply hinj
    show x ᵥ* Svv = (qCoef m Svv See x N • marketPortfolio n) ᵥ* Svv
    rw [← hcomp, smul_vecMul]
    funext j
    simp [vecMul, dotProduct, Finset.mul_sum]
  refine ⟨⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, h⟩⟩, ⟨fun h => ?_, hii⟩⟩
  · have := hi c hc
    have hq : qCoef m Svv See x N = c := by
      unfold qCoef; rw [this]; rfl
    rw [hq]; exact hc
  · have := hi _ h
    funext i
    unfold thetaVec
    rw [this]; rfl
