-- Prove2me | solution 1 for GlobalTheory.NL.EvdR.exists_ev_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:59:15.82332+00:00
-- url     : https://prove2.me/submissions/80807fe2-bdbd-458f-a56b-7e1fde5d1604

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_58.hex_b4.Thm_Bridge_exists_power_series_evaluation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.EvdR
namespace GlobalTheory.NL.EvdR
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K LL : FinExt l) (s : ℕ) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) :
    ∃ ev : PowerSeries ↥LL.1 →+* P.R.BdR,
      (∀ (f : PowerSeries ↥LL.1) (M : ℕ),
        ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * tS P s ^ k ∈ (P.PD K).Fil (M : ℤ)) ∧
      (∀ (f : PowerSeries ↥LL.1) (M : ℕ), ev f ∈ (P.PD K).Fil (M : ℤ) ↔ PowerSeries.X ^ M ∣ f) ∧
      IsUnit (tS P s) ∧
      (∀ (a : ℤ) (b : P.R.BdR), tS P s * b ∈ (P.PD K).Fil (a + 1) ↔ b ∈ (P.PD K).Fil a) ∧
      ∀ b : P.R.BdR, (∀ a : ℤ, b ∈ (P.PD K).Fil a) → b = 0 := by
  first | exact Bridge.exists_power_series_evaluation | exact Bridge.exists_power_series_evaluation .. | (intros; apply Bridge.exists_power_series_evaluation <;> assumption)
end GlobalTheory.NL.EvdR
