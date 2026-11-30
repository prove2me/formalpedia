-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceFormLelong_proof_67b6df63d4a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:56.890719+00:00
-- url     : https://prove2.me/submissions/14c36fc1-a5a1-4403-81fd-d41bca71e11c

import Mathlib
import Definitions.hex_e8.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelong
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceComponents
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_01.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegTail
import Definitions.hex_ba.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightMassFinite
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_a9.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormLelong
import Theorems.hex_2d.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_SliceFormLelong_ne_zero_of_mem_bf6342e133f2
import Theorems.hex_98.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_SliceFormLelong_tendsto_varietyIntegral_sliceCutoff_mul_224913380750
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_db.hex_99.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_dim_component_linForm_8c41886dbd0e
import Theorems.hex_2b.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_contDiff_7cec4fd39f55
import Theorems.hex_80.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_hasCompactSupport_bc9ece2fd11b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Filter Topology Matrix ComplexSets
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights
namespace SliceFormLelong
theorem _root_.solution (hI : SliceIdeal.Statement) (hC : SliceComponents.Statement)
    (hM : SliceWeightMassFinite.Statement) (hK : SliceFormLelongCompact.Statement)
    (hT : SliceRegTail.Statement) : SliceFormLelong.Statement := by
  intro n e h W F u' ℓ a hW hF hu hℓ hℓP ha hsa
  obtain ⟨hprime, hdim, huJ⟩ := hI n (e + 1) W F ℓ hW hF hℓ
  obtain ⟨-, himg, -⟩ := hC n W u' ℓ hW hℓP
  have hmem1 : ∀ K : Ideal (MvPolynomial (Fin n) ℂ), linForm ℓ - 1 ∈ K ⊔ Ideal.span {linForm ℓ - 1} :=
    fun _ => Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hac : ContinuousOn a {x | x ≠ 0} := hsa.continuousOn
  have hmin : ∀ P ∈ (divCycle W u').support, P ⊔ Ideal.span {linForm ℓ - 1} ∈
      (W ⊔ Ideal.span {linForm ℓ - 1} ⊔ Ideal.span {linForm u'}).minimalPrimes := fun P hP => by
    rw [← himg]
    exact Set.mem_image_of_mem _ (Finset.mem_coe.mpr hP)

  have hL := (tendsto_finsetSum _ fun P hP =>
    (SliceFormLelong.tendsto_varietyIntegral_sliceCutoff_mul h _ ℓ a hM (hmin P hP).1.1 (hmem1 P)
      (IndefiniteRowSideFullHecke.ComplexSets.dim_component_linForm hprime hdim (huJ u' hu) (hmin P hP)) ha hac).const_mul
        ((divCycle W u' P : ℕ) : ℝ)).sub
    (SliceFormLelong.tendsto_varietyIntegral_sliceCutoff_mul h _ ℓ a hM hprime (hmem1 W) hdim ha hac)

  have hKk := fun k : ℕ => hK n e h W F u' ℓ (fun x => sliceCut h k x * a x) hW hF hu hℓ hℓP
    ⟨{x | x ≠ 0}, isOpen_compl_singleton, fun x hx => SliceFormLelong.ne_zero_of_mem (hmem1 W) hx,
      (SliceCut.contDiff h k).contDiffOn.mul hsa⟩ (SliceCut.hasCompactSupport h k).mul_right
  have key : ∀ δ x y z w : ℝ, |x - y| ≤ δ / 3 → |y - z| < δ / 3 → |z - w| < δ / 3 → |x - w| < δ := by
    intro δ x y z w h1 h2 h3
    have := abs_sub_le x y w
    have := abs_sub_le y z w
    linarith
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨K, hKt⟩ := hT n e h W F u' ℓ a hW hF hu hℓ hℓP ha hac (δ / 3) (by positivity)
  obtain ⟨k, hkK, hk⟩ :=
    ((eventually_ge_atTop K).and (Metric.tendsto_nhds.mp hL (δ / 3) (by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hKk k) (δ / 3) (by positivity), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds one_pos)] with ε hε hε0 hε1
  rw [Real.dist_eq] at hε hk ⊢
  exact key δ _ _ _ _ (hKt k hkK ε ⟨hε0, hε1⟩) hε hk
end SliceFormLelong
end GroundTheory.Heights₂.Heights
