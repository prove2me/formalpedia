-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_dataAt_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:59:19.19923+00:00
-- url     : https://prove2.me/submissions/7ee53670-3f22-4285-9df5-165bc5f83953

import Mathlib
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_84.hex_51.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MarkedSchemeWithCenter
import Theorems.hex_b6.hex_75.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_dataAt_of_lt_length
import Theorems.hex_91.hex_91.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_dataAt_length
import Theorems.hex_45.hex_d2.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_dataAt_of_length_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
variable (s : MarkedBlowupSequenceData p I m E)
  (t : MarkedBlowupSequenceData (s.proj s.toBlowupSequenceData.length ≫ p) (s.ideal s.toBlowupSequenceData.length) m
    (s.boundary s.toBlowupSequenceData.length))
namespace FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
theorem _root_.solution (hinv : ComapIsoInvariance.{u}) (P : MarkedSchemeWithCenter.{u} k → Prop)
    (hP : IsInvariantUnderIso P)
    (hs : ∀ i < s.toBlowupSequenceData.length, P (s.dataAt i))
    (ht : ∀ i < t.toBlowupSequenceData.length, P (t.dataAt i))
    (i : ℕ) (hi : i < (s.append t hinv).toBlowupSequenceData.length) :
    P ((s.append t hinv).dataAt i) := by
  have hN : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with hlt | heq | hgt
  · rw [append_dataAt_of_lt_length s t hinv hlt]
    exact hP (s.dataAt i) _ _ (hs i hlt)
  · subst heq
    rw [append_dataAt_length s t hinv]
    exact hP _ _ _ (hP (t.dataAt 0) _ _ (ht 0 (by omega)))
  · rw [append_dataAt_of_length_lt s t hinv hgt]
    exact hP (t.dataAt (i - s.toBlowupSequenceData.length)) _ _
      (ht (i - s.toBlowupSequenceData.length) (by omega))
end FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
