-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_idealMod_sup_mul_le_8597a18b0759
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:45:41.609298+00:00
-- url     : https://prove2.me/submissions/2a1c87b7-31a4-445c-9a0e-ec2701a4e847

import Mathlib
import Definitions.hex_e1.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StCutRestrLenExact
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_34.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionMulInj
import Definitions.hex_8e.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeAway
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_6f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PZeroIdealChart
import Definitions.hex_83.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCutRestrLenExact
import Theorems.hex_73.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_homogeneousComponent_mul_mem_420e5fb24bd2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
theorem _root_.solution (L : LineBundle S x) (σ : Ω) {pp : Ideal (Poly S N)}
    (hpp : ∀ f ∈ pp, ∀ d : ℕ, homogeneousComponent d f ∈ pp) (I : Chart x) :
    idealMod (pp ⊔ zeroIdeal L.toSubSystem σ) I * L.sub I ≤
      idealMod pp I * L.sub I ⊔ Submodule.span (chartRing S x I) {σ} := by
  classical
  obtain ⟨i, hi⟩ := I.2.1
  have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)
  refine Submodule.mul_le.mpr fun m hm δ hδ => ?_
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, t, d, hf, ht, hfd, htd, rfl⟩ := hz
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hf
    have hf' : f = homogeneousComponent d a + homogeneousComponent d b := by
      rw [← map_add, hab, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hfd),
        if_pos rfl]
    rw [hf', map_add, add_div, add_mul]
    refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.subset_span ⟨_, t, d, hpp a ha d, ht,
      homogeneousComponent_isHomogeneous d a, htd, rfl⟩) hδ) ?_
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (StepThree.Away.homogeneousComponent_mul_mem L.toSubSystem σ I hi hb d δ hδ)
    have hq : x i ^ d / aeval x t ∈ chartRing S x I :=
      ⟨X i ^ d, t, d, ht, isHomogeneous_X_pow i d, htd, by rw [map_pow, aeval_X]⟩
    have ht0 := eval_ne_zero_of_mem_monos I ht
    refine Submodule.mem_span_singleton.mpr ⟨⟨_, hq⟩ * r, ?_⟩
    rw [chartRing_smul_def] at hr
    rw [chartRing_smul_def, Subalgebra.coe_mul, div_mul_eq_mul_div (aeval x (homogeneousComponent d b)), ← hr]
    field_simp
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a z _ hz =>
    rw [chartRing_smul_def, mul_assoc, ← chartRing_smul_def]
    exact Submodule.smul_mem _ a hz
end GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
