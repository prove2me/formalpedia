-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.hasStrict_exp_entry
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:20:03.447624+00:00
-- url     : https://prove2.me/submissions/b4d51a39-a3ec-4d83-a926-88189f299ccf

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
open scoped Matrix.Norms.Operator
theorem solution (a c : Fin r) :
    HasStrictFDerivAt (fun Z : Fin r → Fin r → ℂ => (NormedSpace.exp (Matrix.of Z) : Matrix (Fin r) (Fin r) ℂ) a c)
      ((ContinuousLinearMap.proj c : (Fin r → ℂ) →L[ℝ] ℂ).comp
        (ContinuousLinearMap.proj a : (Fin r → Fin r → ℂ) →L[ℝ] (Fin r → ℂ))) 0 := by
  let : NormedRing (Matrix (Fin r) (Fin r) ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℂ) := Matrix.linftyOpNormedAlgebra
  have hexp : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ)
      (1 : Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ) 0 := hasStrictFDerivAt_exp_zero
  let eOf : (Fin r → Fin r → ℂ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun Z => Matrix.of Z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eP : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M a c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L : (Fin r → Fin r → ℂ) →L[ℝ] Matrix (Fin r) (Fin r) ℂ := LinearMap.toContinuousLinearMap eOf
  let P : Matrix (Fin r) (Fin r) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap eP
  have hL0 : L 0 = 0 := map_zero L
  have hexp' : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ)
      (1 : Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ) (L 0) := by rw [hL0]; exact hexp
  have h := P.hasStrictFDerivAt.comp (0 : Fin r → Fin r → ℂ) (hexp'.comp (0 : Fin r → Fin r → ℂ) L.hasStrictFDerivAt)
  have hD : (P.comp ((1 : Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ).comp L)) =
      ((ContinuousLinearMap.proj c : (Fin r → ℂ) →L[ℝ] ℂ).comp
        (ContinuousLinearMap.proj a : (Fin r → Fin r → ℂ) →L[ℝ] (Fin r → ℂ))) := by
    ext Z; rfl
  exact h.congr_fderiv hD
