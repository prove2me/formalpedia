-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_secs_eq_secOver_b8b29e8184f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:58:09.575195+00:00
-- url     : https://prove2.me/submissions/d6afc320-ce2b-449b-b1b3-3ef7f45862cd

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
import Theorems.hex_af.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_graph_iff_76192bbb5731
import Theorems.hex_99.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secs_iff_f187cd14b5e6
import Theorems.hex_6f.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_iff_graph_749c4c39b178
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a7.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_mem_twist_twistSys_iff_89a1717ba8b8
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (c : ℤ) :
    (Q.twist (Kleiman.twistSys S x c)).secs =
      secOver S (graphVec x s) (graphDeg n + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg baseBlock) := by
  ext t
  rw [mem_secs_iff, mem_secOver_graph_iff]
  have hb1 : (graphDeg n + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg baseBlock) (Sum.inl ()) = -n + c := by
    simp [IndefiniteRowSideFullHecke.Kleiman2.baseDeg]
  have hb2 : (graphDeg n + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg baseBlock) (Sum.inr ()) = 1 := by
    simp [IndefiniteRowSideFullHecke.Kleiman2.baseDeg]
  rw [hb1, hb2]
  have key : ∀ i (hi : x i ≠ 0), t ∈ (Q.twist (Kleiman.twistSys S x c)).sub (Kleiman.singleChart hi) ↔
      x i ^ (-c) * t ∈ Q.sub (Kleiman.singleChart hi) := by
    intro i hi
    rw [TranslateEq.mem_twist_twistSys_iff Q.toSubSystem c _ (Finset.mem_singleton_self i)]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : x i ^ (-c) * x i ^ c • y = y := by
        rw [smul_eq_mul, zpow_neg, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero c hi), one_mul]
      rw [this]; exact hy
    · intro h
      refine ⟨_, h, ?_⟩
      rw [smul_eq_mul, zpow_neg, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero c hi), one_mul]
  have hmul : ∀ i j, x i ≠ 0 → x i ^ (-c) * t * (x i ^ n * (s j)⁻¹) =
      t * (x i ^ (-(-n + c)) * s j ^ (-(1 : ℤ))) := by
    intro i j hi
    rw [zpow_neg_one, show -(-n + c) = n + -c by ring, zpow_add₀ hi]
    ring
  constructor
  · intro h i j hi hj
    rw [← hmul i j hi]
    exact (mem_sub_iff_graph Q n s hgen hi _).mp ((key i hi).mp (h i hi)) j hj
  · intro h i hi
    refine (key i hi).mpr ((mem_sub_iff_graph Q n s hgen hi _).mpr fun j hj => ?_)
    rw [hmul i j hi]
    exact h i j hi hj
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
