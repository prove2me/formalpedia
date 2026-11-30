-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.comp_hom_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:16:57.629831+00:00
-- url     : https://prove2.me/submissions/f1cbc626-d5e4-496e-b87f-4d9a35ca8fdd

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_e5.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsCompactSubgroupOf
import Definitions.hex_22.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_ContinuousHom
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_4f.hex_00.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMul
import Theorems.hex_13.hex_eb.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMulH
import Theorems.hex_14.hex_81.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcH
import Theorems.hex_80.hex_b3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcSp
import Theorems.hex_99.hex_d7.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_scH
import Theorems.hex_ae.hex_68.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_t2Sp
import Theorems.hex_69.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdH
import Theorems.hex_81.hex_6e.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdSp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker MulAction
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BStep
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] t2Sp lcSp tdSp contSMul lcH tdH scH contSMulH
namespace PositivityTheory.RgUd.TP.Nil.Orb
theorem _root_.solution (t : kˣ) {f : Sp k n → ℂ} (hf : f ∈ supportedIn UU) :
    (fun q => f (PositivityTheory.RgUd.TP.Nil.hom t q)) ∈ supportedIn UU := by
  refine ⟨⟨hf.1.1.comp_continuous (homE (n := n) t).continuous, hf.1.2.comp_homeomorph (homE t)⟩, fun q hq => ?_⟩
  have := hf.2 (show PositivityTheory.RgUd.TP.Nil.hom t q ∈ Function.support f from hq)
  exact this
end PositivityTheory.RgUd.TP.Nil.Orb
