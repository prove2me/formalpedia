-- Prove2me | solution 2 for GlobalTheory.TypeAsm.GramPf.phiV_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:23.527268+00:00
-- url     : https://prove2.me/submissions/c5e82ee4-31e2-496f-b776-36b61303ca51

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_TypeAsm_GramPf_pl_vOf
import Theorems.hex_20.hex_64.Thm_GlobalTheory_TypeAsm_GramPf_crd_smul
import Theorems.hex_1d.hex_10.Thm_GlobalTheory_TypeAsm_GramPf_rv_smul
import Theorems.hex_f0.hex_7c.Thm_Formalism_L2_SG_Pf_Level_rv_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace GlobalTheory.TypeAsm.GramPf
theorem _root_.solution (C : Choice X 1) (τ : D.what₂.Tau) (c : D.host.E) (x : (VS D).V) :
    GlobalTheory.TypeAsm.phiV C τ (c • x) = embS D τ c • GlobalTheory.TypeAsm.phiV C τ x := by
  unfold GlobalTheory.TypeAsm.phiV
  rw [crd_smul, rv_smul, Matrix.mulVec_smul, X.φ_eq, pl_vOf, RingEquiv.apply_symm_apply]
end GlobalTheory.TypeAsm.GramPf
