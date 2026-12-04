-- Prove2me | solution 1 for Bridge.TateSpanAlt.reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:10:10.663825+00:00
-- url     : https://prove2.me/submissions/6fc4ad5b-6b58-43e4-9a70-89d13a4f8392

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_bb.hex_65.Thm_P2M_Bridge_TateSpanAlt_main__60277da4d727
import Theorems.hex_8e.hex_77.Thm_Bridge_TateSpanAlt_mem_zero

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
    (h1 : GlobalTheory.NL.tS P s ∈ (P.PD K).Fil 1) (h2 : GlobalTheory.NL.tS P s ∉ (P.PD K).Fil 2) :
    ∃ ev : PowerSeries ↥LL.1 →+* P.R.BdR,
      (∀ f (M : ℕ), (ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * GlobalTheory.NL.tS P s ^ k) ∈
        (P.PD K).Fil M) ∧
      (∀ f (M : ℕ), ev f ∈ (P.PD K).Fil M ↔ (PowerSeries.X : PowerSeries ↥LL.1) ^ M ∣ f) ∧
      IsUnit (GlobalTheory.NL.tS P s) ∧
      (∀ (a : ℤ) (b : P.R.BdR), GlobalTheory.NL.tS P s * b ∈ (P.PD K).Fil (a + 1) ↔ b ∈ (P.PD K).Fil a) ∧
      ∀ b : P.R.BdR, (∀ a, b ∈ (P.PD K).Fil a) → b = 0 :=
  main' l _ (fun a x => x ∈ (P.PD K).Fil a) (fun a x => T.fil K a x) _ h1 h2 ι.toRingHom
    (fun x => by
      haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
      exact mem_zero l P AI T K ((IsIntegral.of_finite ℚ_[l] x).map ι))
end Bridge.TateSpanAlt
