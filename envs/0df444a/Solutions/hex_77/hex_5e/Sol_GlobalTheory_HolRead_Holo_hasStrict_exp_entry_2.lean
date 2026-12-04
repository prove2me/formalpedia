-- Prove2me | solution 2 for GlobalTheory.HolRead.Holo.hasStrict_exp_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:04.379401+00:00
-- url     : https://prove2.me/submissions/0cf2bf31-006c-4013-9b5a-37e26be6be2d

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
namespace GlobalTheory.HolRead.Holo
theorem _root_.solution (a c : Fin r) :
    HasStrictFDerivAt (fun Z : Fin r → Fin r → ℂ => (NormedSpace.exp (Matrix.of Z) : Matrix (Fin r) (Fin r) ℂ) a c)
      ((ContinuousLinearMap.proj c : (Fin r → ℂ) →L[ℝ] ℂ).comp
        (ContinuousLinearMap.proj a : (Fin r → Fin r → ℂ) →L[ℝ] (Fin r → ℂ))) 0 := by
  let i : (Fin r → Fin r → ℂ) →L[ℝ] Matrix (Fin r) (Fin r) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  let p : Matrix (Fin r) (Fin r) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a c)
  have h0 : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → _) (1 : _ →L[ℝ] _) (i 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  have h := p.hasStrictFDerivAt.comp 0 (h0.comp 0 i.hasStrictFDerivAt)
  exact h
end GlobalTheory.HolRead.Holo
