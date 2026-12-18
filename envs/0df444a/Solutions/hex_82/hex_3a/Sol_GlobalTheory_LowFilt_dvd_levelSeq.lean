-- Prove2me | solution 1 for GlobalTheory.LowFilt.dvd_levelSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:38:21.61584+00:00
-- url     : https://prove2.me/submissions/681fd077-7715-461b-9206-e8e0f4fcfa7f

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_92.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedSubmoduleOfFinrankLeStatement
import Definitions.hex_1c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeIsotropicPairStatement
import Definitions.hex_3c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeTransversalIsotropicStatement
import Definitions.hex_f6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryKernelCoisotropicModStatement
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleIsometriesCoisotropicKernels
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_cd.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_IsCoverHalf_dvd
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
namespace GlobalTheory.LowFilt
theorem _root_.solution (N : ℕ) {n : ℕ} (hn : 0 < n) : n ∣ levelSeq N n :=
  Dvd.dvd.mul_left (Nat.dvd_factorial hn (Nat.le_succ n)) N
end GlobalTheory.LowFilt
