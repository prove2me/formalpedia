-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_lact
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:42:38.424149+00:00
-- url     : https://prove2.me/submissions/712348e1-5e38-4279-b0db-243bba6e0cdf

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD in
theorem aux_hermC_inv {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (τ : X.Ψ) (u v : Fin r → ℂ) :
    hermC τ.1 X.Gm (Matrix.mulVec ((γ : Matrix (Fin r) (Fin r) E).map τ.1) u)
        (Matrix.mulVec ((γ : Matrix (Fin r) (Fin r) E).map τ.1) v) = hermC τ.1 X.Gm u v := by
  classical
  set M : Matrix (Fin r) (Fin r) ℂ := (γ : Matrix (Fin r) (Fin r) E).map τ.1 with hM
  set G' : Matrix (Fin r) (Fin r) ℂ := X.Gm.map τ.1 with hG'
  have hE : ∀ i j, ∑ a, ∑ b, (γ : Matrix (Fin r) (Fin r) E) a i * X.Gm a b * cc ((γ : Matrix (Fin r) (Fin r) E) b j) = X.Gm i j := by
    intro i j
    have h := (X.Γ_stab γ hγ).1 (Pi.single i 1) (Pi.single j 1)
    simpa [herm, cc, Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hC : ∀ i j, ∑ a, ∑ b, M a i * G' a b * (starRingEnd ℂ) (M b j) = G' i j := by
    intro i j
    have h := congrArg τ.1 (hE i j)
    simpa [hM, hG', map_sum, map_mul, cc, IsCMField.complexEmbedding_complexConj, Matrix.map_apply] using h
  have hdef : ∀ u v : Fin r → ℂ, hermC τ.1 X.Gm u v = u ⬝ᵥ (G' *ᵥ (fun b => (starRingEnd ℂ) (v b))) := by
    intro u v
    simp only [hermC, dotProduct, Matrix.mulVec, hG', Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  have hconj : (fun b => (starRingEnd ℂ) ((M *ᵥ v) b)) = (M.map (starRingEnd ℂ)) *ᵥ (fun b => (starRingEnd ℂ) (v b)) := by
    funext b
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hG : Mᵀ * (G' * M.map (starRingEnd ℂ)) = G' := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [← hC i j]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  have step : ∀ w : Fin r → ℂ, (M *ᵥ u) ⬝ᵥ ((G' * M.map (starRingEnd ℂ)) *ᵥ w) = u ⬝ᵥ (G' *ᵥ w) := by
    intro w
    have h2 : Mᵀ * (G' * M.map (starRingEnd ℂ)) = G' := hG
    calc (M *ᵥ u) ⬝ᵥ ((G' * M.map (starRingEnd ℂ)) *ᵥ w)
        = (u ᵥ* Mᵀ) ⬝ᵥ ((G' * M.map (starRingEnd ℂ)) *ᵥ w) := by rw [Matrix.vecMul_transpose]
      _ = ((u ᵥ* Mᵀ) ᵥ* (G' * M.map (starRingEnd ℂ))) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
      _ = (u ᵥ* (Mᵀ * (G' * M.map (starRingEnd ℂ)))) ⬝ᵥ w := by rw [Matrix.vecMul_vecMul]
      _ = (u ᵥ* G') ⬝ᵥ w := by rw [h2]
      _ = u ⬝ᵥ (G' *ᵥ w) := (Matrix.dotProduct_mulVec _ _ _).symm
  rw [hdef, hdef, hconj, Matrix.mulVec_mulVec]
  exact step _

open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD in
theorem aux_gram_lact {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (x : Frame X.Ψ r) (τ : X.Ψ) :
    gram τ.1 X.Gm (mat (lact γ x) τ) = gram τ.1 X.Gm (mat x τ) := by
  ext a b
  have hcol : ∀ c, ReciprocityTheory.ChartRestriction.G.FD.col (mat (lact γ x) τ) c =
      Matrix.mulVec ((γ : Matrix (Fin r) (Fin r) E).map τ.1) (ReciprocityTheory.ChartRestriction.G.FD.col (mat x τ) c) := by
    intro c; funext k
    simp [ReciprocityTheory.ChartRestriction.G.FD.col, mat, lact, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.map_apply]
    rfl
  simp only [ReciprocityTheory.ChartRestriction.G.FD.gram, Matrix.of_apply, hcol]
  exact aux_hermC_inv X hγ τ _ _

open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD in
theorem aux_dom_lact {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    lact γ x ∈ X.dom := by
  intro τ
  have h := hx τ
  refine ⟨?_, fun i => ?_⟩
  · have hm : mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := by
      ext a b; simp [mat, lact, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]; rfl
    rw [hm, Matrix.det_mul]
    refine mul_ne_zero ?_ h.1
    rw [show ((γ : Matrix (Fin r) (Fin r) E).map τ.1).det = τ.1 (γ : Matrix (Fin r) (Fin r) E).det from (RingHom.map_det τ.1 _).symm]
    have : (γ : Matrix (Fin r) (Fin r) E).det ≠ 0 := by
      have := (Matrix.GeneralLinearGroup.det γ).ne_zero
      simpa using this
    exact (map_ne_zero τ.1).mpr this
  · have := h.2 i
    simpa [dmin, aux_gram_lact X hγ x τ] using this
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
theorem _root_.solution {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    lact γ x ∈ X.dom  := by
  exact aux_dom_lact X hγ hx

