-- Prove2me | solution 1 for P2M_Bridge_TateSpanAlt_reduction__368518524984
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:28.762208+00:00
-- url     : https://prove2.me/submissions/3dcc5eb6-6a82-4e6e-86d8-c3f5074e9071

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_92.hex_1d.Thm_Bridge_TateSpanAlt_reduction
import Theorems.hex_7a.hex_55.Thm_Bridge_TateSpanAlt_tS_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt
namespace Bridge.TateSpanAlt
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K LL : FinExt l) (s : ℕ) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR)
    (h1 : P.ιB P.tB ∈ (P.PD K).Fil 1) (h2 : P.ιB P.tB ∉ (P.PD K).Fil 2) :
    ∃ ev : PowerSeries ↥LL.1 →+* P.R.BdR,
      (∀ f (M : ℕ), (ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * GlobalTheory.NL.tS P s ^ k) ∈
        (P.PD K).Fil M) ∧
      (∀ f (M : ℕ), ev f ∈ (P.PD K).Fil M ↔ (PowerSeries.X : PowerSeries ↥LL.1) ^ M ∣ f) ∧
      IsUnit (GlobalTheory.NL.tS P s) ∧
      (∀ (a : ℤ) (b : P.R.BdR), GlobalTheory.NL.tS P s * b ∈ (P.PD K).Fil (a + 1) ↔ b ∈ (P.PD K).Fil a) ∧
      ∀ b : P.R.BdR, (∀ a, b ∈ (P.PD K).Fil a) → b = 0 :=
  reduction l P AI T K LL s ι ((tS_mem_iff l P AI T K s 1).2 h1)
    (fun h => h2 ((tS_mem_iff l P AI T K s 2).1 h))
end Bridge.TateSpanAlt
