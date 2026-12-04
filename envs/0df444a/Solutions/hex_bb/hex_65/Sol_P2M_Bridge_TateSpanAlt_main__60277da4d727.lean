-- Prove2me | solution 1 for P2M_Bridge_TateSpanAlt_main__60277da4d727
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:16.072709+00:00
-- url     : https://prove2.me/submissions/b3d92d5a-5768-4068-8664-bbf1b6f5a75b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_fc.hex_69.Thm_Bridge_TateSpanAlt_main
import Theorems.hex_71.hex_da.Thm_Bridge_TateSpanAlt_exists_gen
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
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
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt
open Reformulated.AutPerF Formalism
open scoped Formalism.Per
namespace Bridge.TateSpanAlt
theorem _root_.solution (l : ℕ) [Fact l.Prime] {B L : Type*} [CommRing B] [Field L]
    (e : B ≃+* Per.BdR l) (Fil : ℤ → B → Prop)
    (hF : ∀ a x, Fil a x ↔ e x ∈ Per.FilD l a) (t : B) (h1 : Fil 1 t) (h2 : ¬ Fil 2 t)
    (ι : L →+* B) (hι : ∀ x, Fil 0 (ι x)) :
    ∃ ev : PowerSeries L →+* B,
      (∀ f (M : ℕ), Fil M (ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * t ^ k)) ∧
      (∀ f (M : ℕ), Fil M (ev f) ↔ (PowerSeries.X : PowerSeries L) ^ M ∣ f) ∧ IsUnit t ∧
      (∀ (a : ℤ) (b : B), Fil (a + 1) (t * b) ↔ Fil a b) ∧ ∀ b, (∀ a, Fil a b) → b = 0 := by
  obtain ⟨π, hπ, ht⟩ := exists_gen l (e t) ((hF _ _).1 h1) (fun h => h2 ((hF _ _).2 h))
  exact main l e Fil hF t π hπ ht ι hι
end Bridge.TateSpanAlt
