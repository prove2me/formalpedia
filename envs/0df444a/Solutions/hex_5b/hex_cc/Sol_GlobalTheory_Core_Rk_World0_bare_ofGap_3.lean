-- Prove2me | solution 3 for GlobalTheory.Core.Rk.World0.bare_ofGap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:34:13.638714+00:00
-- url     : https://prove2.me/submissions/a6dddf22-50a3-4b64-9deb-14f17b894c26

import Mathlib
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_39.hex_29.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_AutomorphicFormsFiniteDimensional
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WuDecayOfGap
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_b8.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinned0OfGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7f.hex_b4.Thm_GlobalTheory_Core_Rk_TrueD_bare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.SG.PackageTie2 Formalism.L2.SG.SpectralTiesReal Formalism.L2.SG.ConcreteSettingExists
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open GlobalTheory.Mem GlobalTheory.Mem.Col2
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)}
theorem solution (w : World0 I l Z) (h : GapHyp (I.rec7 l Z)) : (w.ofGap h).bare = w := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold w.ofGap; try unfold bare; first | rfl | ring | abel | norm_num | simp_all | grind)
