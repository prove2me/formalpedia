-- Prove2me | solution 1 for Formalism.L2.Th1.GD.ShapeLin_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:03:23.869252+00:00
-- url     : https://prove2.me/submissions/35044bc6-7009-4cf4-9294-705cd1019a22

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Theorems.hex_57.hex_a7.Thm_Formalism_L2_Th1_GD_GramSeries_proof
import Theorems.hex_7a.hex_7c.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_linSub_linSub
import Theorems.hex_12.hex_94.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_smul
import Theorems.hex_94.hex_3a.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_linSub_diag4_tens4
import Theorems.hex_7c.hex_2b.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_pair_form
import Theorems.hex_37.hex_ae.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_cc_quadForm
import Theorems.hex_77.hex_2b.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_jetsIn_quadForm
import Theorems.hex_4c.hex_d3.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_gramFrameComposition_mvExp_fact
import Theorems.hex_62.hex_fb.Thm_Formalism_ELL_SubstitutionCoefficientCongruence_mem_unitBall
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_15.hex_5f.Thm_Formalism_L2_Th1_G_HurwitzJetIntegrality_coeff_inBlock_embDomain
import Theorems.hex_6c.hex_07.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_tensor_four_mul
import Theorems.hex_10.hex_7e.Thm_Formalism_L2_Th1_G_jetsFourth
import Theorems.hex_ea.hex_c1.Thm_Formalism_L2_Th1_G_jetsInNorm
import Theorems.hex_b1.hex_ed.Thm_Formalism_L2_Th1_G_shapeCong
import Theorems.hex_56.hex_22.Thm_Formalism_L2_Th1_G_shapeOrth
import Theorems.hex_9b.hex_d9.Thm_P2M_Formalism_L2_Th1_C_formalExpLaws__2cc2f6cc9e35
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open GramFrameCompositionLinFacts
namespace Formalism.L2.Th1.GD
theorem _root_.solution : ShapeLin := by
  intro K _ _ _ l linv ph d hlog h1 hph hS hd h2 n _ T γ G hG hT H _ _ N0 N1 M Cm u th q hCm hγ hth hq hgram
  classical
  have hmem : ∀ x : K, x ∈ Formalism.G.unitBall K ↔ ‖x‖ ≤ 1 := fun x => Formalism.ELL.SubstitutionCoefficientCongruence.mem_unitBall
  obtain ⟨h0, _, hadd, _⟩ := formalExpLaws' K ((Bool × H) × Fin N0 × Fin N1)
  obtain ⟨h04, _, hadd4, _⟩ := formalExpLaws' K (Fin 4 × ((Bool × H) × Fin N0 × Fin N1))
  have hccβ : MvPowerSeries.constantCoeff (betaPair H N0 N1 u) = 0 := by
    unfold betaPair
    simp
  have hccB : ∀ a : Fin 4, MvPowerSeries.constantCoeff (inBlock a (betaPair H N0 N1 u)) = 0 := fun a => by
    have h := Formalism.L2.Th1.G.HurwitzJetIntegrality.coeff_inBlock_embDomain a (betaPair H N0 N1 u) 0
    rw [Finsupp.embDomain_zero] at h
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hccβ]
  have hccbe : MvPowerSeries.constantCoeff (∑ a : Fin 4, inBlock a (betaPair H N0 N1 u)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => hccB a
  have hccs : ∀ {ι : Type} (r : K) (f : MvPowerSeries ι K), MvPowerSeries.constantCoeff f = 0 →
      MvPowerSeries.constantCoeff (r • f) = 0 := fun r f hf => by
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, hf, mul_zero]
  have hQ : JetsIntegral (quadForm q) :=
    (jetsInNorm K _ _).mpr (jetsIn_quadForm (fun x y => (hmem _).mpr (hq x y)))
  have hgram' : linSub Cm (sqSum (fun _ => (1 : K))) =
      MvPowerSeries.C 2 * ∑ a : Fin 4, inBlock a (betaPair H N0 N1 u) + MvPowerSeries.C th * quadForm q := by
    rw [GramSeries_proof]
    simp only [one_mul, hgram, map_add, add_mul, Finset.sum_add_distrib]
    rw [pair_form]
    congr 1
    unfold quadForm
    simp only [map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  obtain ⟨J, hJ, hJeq⟩ := shapeOrth K l linv ph d hlog h1 hph hS (Fin 4 × n) (fun _ => (1 : K))
    (fun _ => by simp) G hG
  have hS0th : ‖jet l ph 2 * th‖ ≤ 1 := by
    rw [norm_mul]
    have hdpos : 0 < ‖(d : K)‖ := norm_pos_iff.mpr hd
    calc ‖jet l ph 2‖ * ‖th‖ ≤ ‖(d : K)‖ ^ (-(1 / 2 : ℝ)) * ‖(d : K)‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul hS.1 hth (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = 1 := by rw [← Real.rpow_add hdpos]; simp
  obtain ⟨sg, hsg, hsgeq⟩ := shapeCong K (Fin 4 × n) (Fin 4 × ((Bool × H) × Fin N0 × Fin N1))
    (jet l ph 2) th (fun _ => (1 : K)) Cm (∑ a : Fin 4, inBlock a (betaPair H N0 N1 u)) (quadForm q)
    h2 hS0th hCm hccbe (cc_quadForm q) hQ hgram' J hJ
  have hdiag : (fun i x => ∑ w, γ i w * Cm w x) = diag4 M := by
    funext ⟨a, i⟩ ⟨b, x⟩
    rw [hγ]
    rfl
  have htens : tens4 (linSub M T) =
      mvExp ((-(jet l ph 2)) • ∑ a : Fin 4, inBlock a (betaPair H N0 N1 u)) * sg := by
    rw [← hsgeq, ← hJeq, ← hT, linSub_linSub, hdiag, linSub_diag4_tens4]
  have hsm : ∑ k : Fin 4, inBlock k (jet l ph 2 • betaPair H N0 N1 u) =
      jet l ph 2 • ∑ a : Fin 4, inBlock a (betaPair H N0 N1 u) := by
    rw [Finset.smul_sum]
    simp only [inBlock_smul]
  refine ⟨linSub M T * mvExp (jet l ph 2 • betaPair H N0 N1 u), ?_, ?_⟩
  · rw [jetsInNorm]
    refine jetsFourth K _ _ _ ?_ ?_
    · intro c hc
      rw [hmem] at hc ⊢
      rw [norm_pow] at hc
      by_contra hlt
      push_neg at hlt
      have : 1 < ‖c‖ ^ 4 := one_lt_pow₀ hlt (by norm_num)
      linarith
    · rw [← jetsInNorm, tensor_four_mul, htens, gramFrameComposition_mvExp_fact (hccs _ _ hccβ), hsm]
      have e : mvExp ((-(jet l ph 2)) • ∑ a : Fin 4, inBlock a (betaPair H N0 N1 u)) *
          mvExp (jet l ph 2 • ∑ a : Fin 4, inBlock a (betaPair H N0 N1 u)) = 1 := by
        rw [← hadd4 _ _ (hccs _ _ hccbe) (hccs _ _ hccbe), neg_smul, neg_add_cancel, h04]
      rw [mul_right_comm, e, one_mul]
      exact hsg
  · show linSub M T = mvExp ((-(jet l ph 2)) • betaPair H N0 N1 u) *
      (linSub M T * mvExp (jet l ph 2 • betaPair H N0 N1 u))
    rw [mul_left_comm, ← hadd _ _ (hccs _ _ hccβ) (hccs _ _ hccβ), neg_smul, neg_add_cancel, h0, mul_one]
end Formalism.L2.Th1.GD
