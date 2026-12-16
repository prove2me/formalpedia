-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.fintype.wl_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:01:11.006343+00:00
-- url     : https://prove2.me/submissions/318db6d4-94ff-4f99-b1fa-c4cfeee48fa4

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_b9.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_FiniteTypes_FintypeHolds
import Theorems.hex_ff.hex_c2.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_wl_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open PositivityTheory.Rg.BcB.E.E3.fintype
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace PositivityTheory.Rg.BcB.E.E3.fintype
theorem _root_.solution (W : Submodule ℂ (Kinf E N → ℂ)) [FiniteDimensional ℂ W] : FiniteDimensional ℂ (Wl W) :=
  Submodule.finiteDimensional_of_le (wl_le W)
end PositivityTheory.Rg.BcB.E.E3.fintype
