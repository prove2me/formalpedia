-- Prove2me | solution 1 for GlobalTheory.EtC.classVanishesAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:30.742588+00:00
-- url     : https://prove2.me/submissions/686eef84-b013-4303-8422-e63dc1a8e197

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomain
import Theorems.hex_54.hex_2e.Thm_GlobalTheory_EtC_FracAway_spMap_comp
import Theorems.hex_80.hex_83.Thm_GlobalTheory_T_etaleCohomology_twisted_filtered_colimit_continuity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
open GlobalTheory.EtC.FracAway
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) (B : Type) [CommRing B] [IsDomain B], ¬ IsField B → IsUnit (q : B) →
    ∀ (n i : ℤ) (x : Ht q (sp B) n i), pull _ (spMap (algebraMap B (FractionRing B))) _ _ x = 0 →
    ∃ f : B, f ≠ 0 ∧ ¬ IsUnit f ∧ pull _ (spMap (algebraMap B (Localization.Away f))) _ _ x = 0 := by
  intro q B _ _ hF hq n i x hx
  have hB1 := (GlobalTheory.T.etaleCohomology_twisted_filtered_colimit_continuity q (diag B) (cocone B) (isColim B) n i).2
  have hq1 : IsUnit (q : Localization.Away (idx1 : Idx B).val) := by
    have := hq.map (algebraMap B (Localization.Away (idx1 : Idx B).val))
    rwa [map_natCast] at this
  have h2 : pull _ (spMap (toFrac (idx1 : Idx B))) _ _
      (pull _ (spMap (algebraMap B (Localization.Away (idx1 : Idx B).val))) _ _ x) = 0 := by
    rw [← pull_comp, ← spMap_comp, toFrac_comp]
    exact hx
  obtain ⟨k, f, hk⟩ := hB1 idx1 (pull _ (spMap (algebraMap B (Localization.Away (idx1 : Idx B).val))) _ _ x) hq1 h2
  obtain ⟨g, hg0, hgu⟩ := Ring.exists_not_isUnit_of_not_isField hF
  have hf : (idx1 : Idx B).val ∣ k.val := leOfHom f
  refine ⟨k.val * g, mul_ne_zero k.ne hg0, fun hu => hgu (isUnit_of_mul_isUnit_right hu), ?_⟩
  have e : algebraMap B (Localization.Away (k.val * g)) =
      (tr (dvd_mul_right k.val g)).comp ((tr hf).comp (algebraMap B (Localization.Away (idx1 : Idx B).val))) := by
    rw [tr_comp, tr_comp]
  rw [e, spMap_comp, pull_comp, spMap_comp, pull_comp]
  have hk' : pull _ (spMap (tr hf)) _ _
      (pull _ (spMap (algebraMap B (Localization.Away (idx1 : Idx B).val))) _ _ x) = 0 := hk
  rw [hk', map_zero]
end GlobalTheory.EtC
