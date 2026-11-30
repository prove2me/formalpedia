-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_graph_iff_76192bbb5731
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:48:59.137988+00:00
-- url     : https://prove2.me/submissions/69869a60-bb77-41d9-8ab7-6df79f3c1cff

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_22.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_eta_34f82f9271e8
import Theorems.hex_81.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphVec_inl
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphVec_inr
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphChart_inl
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphChart_inr
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphDeg_inl
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphDeg_inr

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {Ω : Type} {N m : ℕ}
variable (S : Type) [CommRing S] [Field Ω] [Algebra S Ω]
variable {S}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (β : Unit ⊕ Unit → ℤ) (t : Ω) :
    t ∈ secOver S (graphVec x s) β ↔ ∀ i j, x i ≠ 0 → s j ≠ 0 →
      t * (x i ^ (-β (Sum.inl ())) * s j ^ (-β (Sum.inr ()))) ∈ graphRing S x s i j := by
  simp only [secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
    Subalgebra.mem_toSubmodule]
  constructor
  · intro h i j hi hj
    have := h (graphChart i j) (by rintro (⟨⟩ | ⟨⟩); exacts [hi, hj])
    rwa [prod_graph] at this
  · intro h c hc
    obtain ⟨i, j, rfl⟩ : ∃ (i : Fin (N + 1)) (j : Fin m), c = graphChart i j :=
      ⟨c (Sum.inl ()), c (Sum.inr ()), graphChart_eta c⟩
    rw [prod_graph]
    exact h i j (hc (Sum.inl ())) (hc (Sum.inr ()))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
