-- Prove2me | solution 1 for GlobalTheory.HeckeIndexPrime.isHeckePrime_of_hkIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:08:21.021485+00:00
-- url     : https://prove2.me/submissions/d90465c2-6e3c-4630-8125-7817bec66c3d

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_00.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseEmbeddingReadingEvalAdelicFunction
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitHeckePrimeOffLevelOfHeckeIndexPlace
import Theorems.hex_99.hex_0d.Thm_Formalism_HermitianLatticeCounting_P_level_notMem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_36.hex_24.Thm_GlobalTheory_GeoTie_charAt_mem
import Theorems.hex_34.hex_7c.Thm_GlobalTheory_GeoTie_charAt_prime
import Theorems.hex_35.hex_ff.Thm_GlobalTheory_HeckeSup_not_dvd_level
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_HeckeSup_split_of_ne
import Theorems.hex_9b.hex_4c.Thm_GlobalTheory_HeckeTieCompare_isSplitPl_iff
import Theorems.hex_35.hex_51.Thm_GlobalTheory_HeckeTieCompare_level_notMem
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_RepsCompare_isSplitPl_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckeIndexPrime
namespace GlobalTheory.HeckeIndexPrime
theorem _root_.solution : ∀ (D : D7) (T0 : CoreJ D), LawsJ T0 → ∀ (i : D.ntw.Tw) (k : ℕ) (P : PlE D.host),
    Formalism.MainNotions.IntegralHeckeForms.HkIdx (X := D.ntw) i k P →
    GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39.IsHeckePrime T0.Q.H T0.Q.l P.asIdeal (charAt P) ∧ charAt P ≠ D.ntw.l i := by
  intro D T0 hL i k P hk
  obtain ⟨_, _, hsp, hS⟩ := hk
  refine ⟨⟨P.isMaximal, GlobalTheory.HeckeSup.split_of_ne ((GlobalTheory.HeckeTieCompare.isSplitPl_iff P).1 hsp), charAt_prime P,
    charAt_mem P, GlobalTheory.HeckeSup.not_dvd_level hL (charAt_mem P) (GlobalTheory.HeckeTieCompare.level_notMem ⟨i, hS⟩)⟩, ?_⟩
  intro he
  apply hS
  have hm : P ∈ Formalism.BasicNotions.placesOver D.host.E (D.ntw.l i) := by
    show ((D.ntw.l i : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
    rw [← he]
    exact charAt_mem P
  exact D.ntw.twistExcludedPlaces_contains_residueChar i hm
end GlobalTheory.HeckeIndexPrime
