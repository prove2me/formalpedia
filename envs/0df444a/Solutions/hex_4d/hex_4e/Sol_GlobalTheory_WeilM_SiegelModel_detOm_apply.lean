-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.detOm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:01.064378+00:00
-- url     : https://prove2.me/submissions/3b902ed9-f9cd-4259-af78-724cf0e9ce08

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
omit [Invertible (2 : R)]
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution (lam : Eˣ →* Circle) (J : Matrix β β E) (X : Type) (g : UG c J) (φ : X → ℂ) :
    detOm lam J X g φ = (lam (GeneralLinearGroup.det (g : GL β E)) : ℂ) • φ := rfl
end GlobalTheory.WeilM.SiegelModel
