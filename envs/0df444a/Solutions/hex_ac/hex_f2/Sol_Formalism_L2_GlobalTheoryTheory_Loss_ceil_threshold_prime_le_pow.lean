-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.ceil_threshold_prime_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:42.193341+00:00
-- url     : https://prove2.me/submissions/76d75339-32bf-4f79-9457-25f77f65c000

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_00.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_one_le
import Theorems.hex_4b.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_absorb
import Theorems.hex_fd.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_Loss_threshold_prime_le_pow
import Theorems.hex_70.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_Loss_threshold_prime_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (sK : SizeK L) (h3 : 3 ≤ L.sc.x) {e : ℝ} (he : 40 ≤ e) :
    ((⌈L.sc.p0 D.R.k⌉₊ : ℕ) : ℝ) ≤ L.sc.x ^ e := by
  have h1 := (Nat.ceil_lt_add_one (threshold_prime_nonneg (L := L))).le
  have h2 := threshold_prime_le_pow sK
  have h4 : (1 : ℝ) ≤ L.sc.x ^ (36 : ℝ) := pe_one_le _ (by norm_num)
  have h5 := pe_absorb L.sc (c := 2) (by linarith) 36
  have h6 : L.sc.x ^ ((36 : ℝ) + 1) ≤ L.sc.x ^ e := Lnk.rpow_mono' _ (by linarith)
  linarith
end Formalism.L2.GlobalTheoryTheory.Loss
