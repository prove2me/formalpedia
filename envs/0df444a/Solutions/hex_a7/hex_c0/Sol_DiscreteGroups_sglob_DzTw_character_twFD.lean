-- Prove2me | solution 1 for DiscreteGroups.sglob.DzTw.character_twFD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:46:31.822701+00:00
-- url     : https://prove2.me/submissions/aa82079b-4a1b-4eb6-97e9-501b249c93dc

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.GLq GlobalTheory.SmGL CategoryTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
namespace DiscreteGroups.sglob.DzTw
theorem _root_.solution (τ : FDRep ℂ (Gn g n)) (χ₀ : (ZMod g)ˣ →* ℂˣ) (y : Gn g n) :
    (twFD τ χ₀).character y = ((χ₀ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) * τ.character y := by
  change LinearMap.trace ℂ τ (((detChar (Fin n) χ₀ y : ℂˣ) : ℂ) • τ.ρ y) =
    ((χ₀ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) * LinearMap.trace ℂ τ (τ.ρ y)
  rw [map_smul, smul_eq_mul, detChar_apply]
end DiscreteGroups.sglob.DzTw
