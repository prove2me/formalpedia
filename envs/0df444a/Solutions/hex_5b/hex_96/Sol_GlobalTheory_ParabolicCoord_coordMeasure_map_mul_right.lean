-- Prove2me | solution 1 for GlobalTheory.ParabolicCoord.coordMeasure_map_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:56:11.385135+00:00
-- url     : https://prove2.me/submissions/b0763401-2a5b-456e-94d8-0c85d4adb059

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_be.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientUnfolding
import Theorems.hex_6f.hex_17.Thm_GlobalTheory_ParabolicCoord_map_mul_right_haar_of_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ParabolicCoord
namespace GlobalTheory.ParabolicCoord
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T) (μQ : Measure Q),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure → μQ.IsHaarMeasure →
    ∀ k, (GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK).map (fun x => x * κ k) = GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK := by
  intro G _ _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ _ Q κ m δ μK μT μQ hQ hκ hm hδ _ _ _ k
  haveI : LocallyCompactSpace Q := hQ.locallyCompactSpace
  haveI : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology (Q : Set G)
  haveI : SigmaCompactSpace Q := inferInstance
  haveI : IsFiniteMeasureOnCompacts μQ := inferInstance
  haveI : SigmaFinite μQ := inferInstance
  haveI : SigmaFinite μT := inferInstance
  haveI : SigmaFinite μK := inferInstance
  haveI : SigmaFinite (μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞)) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.coe_ne_top
  have hf : Measurable (fun p : K × T × Q => (p.2.2 : G) * (m p.2.1)⁻¹ * κ p.1) := by
    have h1 : Measurable (fun p : K × T × Q => (p.2.2 : G)) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
    have h2 : Measurable (fun p : K × T × Q => m p.2.1) :=
      hm.continuous.measurable.comp (measurable_fst.comp measurable_snd)
    have h3 : Measurable (fun p : K × T × Q => κ p.1) := hκ.measurable.comp measurable_fst
    exact (h1.mul h2.inv).mul h3
  unfold coordMeasure
  rw [Measure.map_map (measurable_mul_const _) hf]
  have hcomp : (fun x : G => x * κ k) ∘ (fun p : K × T × Q => (p.2.2 : G) * (m p.2.1)⁻¹ * κ p.1)
      = (fun p : K × T × Q => (p.2.2 : G) * (m p.2.1)⁻¹ * κ p.1) ∘ Prod.map (fun x : K => x * k) id := by
    funext p; simp [mul_assoc, map_mul]
  rw [hcomp, ← Measure.map_map hf ((measurable_mul_const k).prodMap measurable_id),
    ← Measure.map_prod_map μK _ (measurable_mul_const k) measurable_id,
    map_mul_right_haar_of_compact, Measure.map_id]
end GlobalTheory.ParabolicCoord
