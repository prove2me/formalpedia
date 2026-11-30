-- Prove2me | solution 1 for GlobalTheory.GaugeEx.ProdBasic.finiteOnCompacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:31:07.998769+00:00
-- url     : https://prove2.me/submissions/127a130b-d123-427d-8a7a-b0f79bc458a5

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_5b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductIntegralPureTensorEqProdStatement
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegralsStatement
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicProperties
import Theorems.hex_14.hex_0c.Thm_GlobalTheory_GaugeEx_ProdBasic_isOpen_box
import Theorems.hex_d3.hex_c6.Thm_GlobalTheory_GaugeEx_ProdBasic_box_mono
import Theorems.hex_a4.hex_f3.Thm_GlobalTheory_GaugeEx_ProdBasic_exists_mem_box
import Theorems.hex_5b.hex_3d.Thm_GlobalTheory_GaugeEx_ProdBasic_measure_rect
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_2d.hex_58.Thm_GlobalTheory_GaugeGlue_adelicTuple_measurableEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdBasic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
variable {b} {ν : Measure (Fin n → Fin M → AF F ⊗[F] E)}
  {mi : Measure (Fin n → Fin M → Ainf F ⊗[F] E)}
  {mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E)}
namespace GlobalTheory.GaugeEx.ProdBasic
theorem _root_.solution (h : IsProd b ν mi mv) : IsFiniteMeasureOnCompacts ν := by
  classical
  refine ⟨fun K hK => ?_⟩
  obtain ⟨S, hS⟩ := hK.elim_directed_cover (box b) (isOpen_box b)
    (fun X _ => Set.mem_iUnion.2 (exists_mem_box b X))
    (fun S T => ⟨S ∪ T, box_mono b Finset.subset_union_left, box_mono b Finset.subset_union_right⟩)
  have hc := (GlobalTheory.GaugeGlue.adelicTuple_measurableEmbedding F E d b n M).2.2
  have hi := hK.image hc.1
  have hv := fun v => hK.image (hc.2 v)
  have key := measure_rect h S hi.measurableSet (fun v => (hv v).measurableSet)
  haveI := h.1.1
  haveI := h.1.2.1
  refine lt_of_le_of_lt (measure_mono fun X hX => ?_) (key.trans_lt ?_)
  · exact ⟨⟨⟨X, hX, rfl⟩, fun v _ => ⟨X, hX, rfl⟩⟩, hS hX⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hi.measure_lt_top
      (ENNReal.prod_lt_top fun v _ => (hv v).measure_lt_top)) ENNReal.ofReal_lt_top
end GlobalTheory.GaugeEx.ProdBasic
