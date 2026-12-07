-- Prove2me | solution 1 for GlobalTheory.T.valuation_bound_of_primePow_dvd_mu_pow_acris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:36.158466+00:00
-- url     : https://prove2.me/submissions/7a845eb5-1cb0-4a49-ac74-5f6a7f493727

import Mathlib
import Definitions.hex_d8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationBoundOfPrimePowDvdMuPowAcris
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_80.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationBoundOfPrimePowDvdMuPowAcrisStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_bd.Thm_GlobalTheory_AcrisMuBound_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ ε : OCb l, IsEps ε → ∀ (j n : ℕ) (x : ℤ_[l]), x ≠ 0 → (l : Per.Acris l) ^ n ∣ ainfToAcris l (muOf ε ^ j * algebraMap ℤ_[l] (Ainf l) x) → (l - 1) * n ≤ (l - 1) * x.valuation + 2 * j := by
  first | exact @GlobalTheory.AcrisMuBound.main | exact GlobalTheory.AcrisMuBound.main | (intros; apply GlobalTheory.AcrisMuBound.main <;> assumption)
end _root_.GlobalTheory.T
