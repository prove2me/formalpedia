-- Prove2me | solution 1 for canonicalExcursionTraceTestMeasurableV7
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T22:27:22.100583+00:00
-- url     : https://prove2.me/submissions/1eb19ba4-c28d-445c-b987-30cdd1fa041c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Theorems.hex_2c.hex_33.Thm_regularExcursionInverseStoppedContactV6
import Theorems.hex_d4.hex_6a.Thm_canonicalStateFromOriginalTripleV3
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set Kyprianou.Ch06.Bridges
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem solution :
    let G : Set (NNReal → ℝ × ℝ × NNReal) := {g |
      (g 0).1 = 0 ∧
      (∀ t, ContinuousWithinAt (fun u => (g u).1) (Ici t) t) ∧
      (∀ t, BddAbove ((fun u => (g u).1) '' Icc 0 t)) ∧
      Monotone (fun t => (g t).2.2) ∧
      (∀ s z, indexedExcursionDataV2 (fun t (_ : Unit) => (g t).1)
        (fun t (_ : Unit) => (g t).2.2) s () = some z → ValidExcursionMarkV2 z)}
    ∀ (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet B → ∃ C : Set (NNReal → ℝ × ℝ × NNReal), MeasurableSet C ∧
      ∀ g ∈ G, canonicalStateFromTripleV3 g ∈ B ↔ g ∈ C := by
  have excursionOptionMeasurableSpacesAgreeV7 :
      (Kyprianou.Ch06.instMeasurableSpaceOption_definitions : MeasurableSpace (Option ExcursionMarkV2)) =
        (Kyprianou.Ch06.instMeasurableOptionExcursionV2 : MeasurableSpace (Option ExcursionMarkV2)) := by
    let u : (ExcursionMarkV2 ⊕ Unit) → (Unit ⊕ ExcursionMarkV2) := Sum.swap
    let v : (Unit ⊕ ExcursionMarkV2) → (ExcursionMarkV2 ⊕ Unit) := Sum.swap
    have hu : Measurable u := measurable_inr.sumElim measurable_inl
    have hv : Measurable v := measurable_inr.sumElim measurable_inl
    ext A
    unfold Kyprianou.Ch06.instMeasurableSpaceOption_definitions Kyprianou.Ch06.instMeasurableOptionExcursionV2
    rw [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_comap]
    constructor
    · rintro ⟨U,hU,rfl⟩
      refine ⟨u ⁻¹' U, hu hU, ?_⟩
      ext o
      cases o <;> rfl
    · rintro ⟨U,hU,rfl⟩
      refine ⟨v ⁻¹' U, hv hU, ?_⟩
      ext o
      cases o <;> rfl
  let G : Set (NNReal → ℝ × ℝ × NNReal) := {g |
    (g 0).1 = 0 ∧
    (∀ t, ContinuousWithinAt (fun u => (g u).1) (Ici t) t) ∧
    (∀ t, BddAbove ((fun u => (g u).1) '' Icc 0 t)) ∧
    Monotone (fun t => (g t).2.2) ∧
    (∀ s z, indexedExcursionDataV2 (fun t (_ : Unit) => (g t).1)
      (fun t (_ : Unit) => (g t).2.2) s () = some z → ValidExcursionMarkV2 z)}
  dsimp only
  let X : NNReal → G → ℝ := fun t g => (g.val t).1
  let L : NNReal → G → NNReal := fun t g => (g.val t).2.2
  have hEval (t : NNReal) : Measurable (fun g : G => g.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  obtain ⟨h1,h2,h3⟩ := pointwiseCanonicalConfigurationMeasurableV2 X L
    (fun t => measurable_fst.comp (hEval t))
    (fun t => measurable_snd.comp (measurable_snd.comp (hEval t)))
    (fun g => g.property.2.2.2.1) (fun g => g.property.1)
    (fun g => g.property.2.1) (fun g => g.property.2.2.1)
    (fun g => g.property.2.2.2.2)
  intro B hB
  let f : G → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    fun g => canonicalStateFromTripleV3 g.val
  have h2' : @Measurable G (Option ExcursionMarkV2) inferInstance
      Kyprianou.Ch06.instMeasurableSpaceOption_definitions (terminalExcursionV2 X L) := by
    rw [excursionOptionMeasurableSpacesAgreeV7]
    exact h2
  have hf : Measurable f := h1.prodMk (h2'.prodMk h3)
  have hc : MeasurableSet (f ⁻¹' B) := hf hB
  change @MeasurableSet G (MeasurableSpace.comap Subtype.val inferInstance) (f ⁻¹' B) at hc
  rw [MeasurableSpace.measurableSet_comap] at hc
  obtain ⟨C,hC,he⟩ := hc
  refine ⟨C,hC,?_⟩
  intro g hg
  change (⟨g,hg⟩ : G) ∈ f ⁻¹' B ↔ (⟨g,hg⟩ : G) ∈ Subtype.val ⁻¹' C
  rw [he]
