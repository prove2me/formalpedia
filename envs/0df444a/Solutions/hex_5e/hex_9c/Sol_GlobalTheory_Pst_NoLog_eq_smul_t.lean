-- Prove2me | solution 1 for GlobalTheory.Pst.NoLog.eq_smul_t
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:42:29.707079+00:00
-- url     : https://prove2.me/submissions/eb68efdd-e375-4030-b997-55ab5ce0a334

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_ac.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExt
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_cc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenAdd
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegral
import Definitions.hex_85.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumFactorial
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Theorems.hex_66.hex_c8.Thm_GlobalTheory_Pst_smul_phiB_tInv
import Theorems.hex_63.hex_16.Thm_GlobalTheory_Pst_tInv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.NoLog
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Pst.NoLog
theorem _root_.solution (P : LocPrime l) (b : P.R.B) (h : P.φB b = (l : ℚ_[l]) • b)
    (hf : P.ιB (b * tInv P) ∈ (P.PD (botExt l)).Fil 0) : ∃ r : ℚ_[l], b = r • P.tB := by
  obtain ⟨r, hr⟩ := (P.PD (botExt l)).fund (b * tInv P)
    (by rw [P.PD_φ, map_mul, h, smul_mul_assoc, ← mul_smul_comm, smul_phiB_tInv]) (by rwa [P.PD_ι])
  exact ⟨r, by rw [Algebra.smul_def, hr, mul_assoc, tInv_mul, mul_one]⟩
end GlobalTheory.Pst.NoLog
