-- Prove2me | solution 1 for GlobalTheory.QuadricHaar.quadric_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:47:29.56899+00:00
-- url     : https://prove2.me/submissions/11e25048-c066-4e1a-acce-a8affe9b9c4a

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizer
import Theorems.hex_21.hex_41.Thm_GlobalTheory_QuadricHaar_exists_const
import Theorems.hex_47.hex_be.Thm_GlobalTheory_UpqTopology_continuous_mat
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal Pointwise
open GlobalTheory GlobalTheory.QuadricHaar
namespace GlobalTheory.QuadricHaar
theorem _root_.solution : ∀ (P Q P' Q' : ℕ) (β : ℝ) (x₀ : Sp P Q) (j : UpqT P' Q' →* UpqT P Q)
    (ν : Measure (Sp P Q)) (μ : Measure (UpqT P Q)) (μ' : Measure (UpqT P' Q')),
    Topology.IsClosedEmbedding j → Set.range j = {g | act g x₀ = x₀} →
    IsFiniteMeasureOnCompacts ν → (∀ᵐ y ∂ν, qf y = β) → (∀ g : UpqT P Q, ν.map (act g) = ν) →
    μ.IsHaarMeasure → μ'.IsHaarMeasure →
    ∃ κ : ℝ≥0, ∀ s : Sp P Q → UpqT P Q, IsSection β x₀ s →
      ∀ f : UpqT P Q → ℝ≥0∞, Measurable f →
        ∫⁻ y, (∫⁻ g', f (s y * j g') ∂μ') ∂ν = κ * ∫⁻ g, f g ∂μ := by
  intro P Q P' Q' β x₀ j ν μ μ' hj hr h1 hS hν h2 h3
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P Q
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P' Q'
  refine exists_const act (fun g h x => ?_) (fun x => Matrix.one_mulVec x) (fun g => ?_) x₀ ?_
    (fun y => qf y = β) j ν μ μ' hj hr hS hν
  · exact (Matrix.mulVec_mulVec x (UpqT.mat g) (UpqT.mat h)).symm
  · exact (continuous_const.matrix_mulVec continuous_id).measurable
  · exact GlobalTheory.UpqTopology.continuous_mat.matrix_mulVec continuous_const
end GlobalTheory.QuadricHaar
