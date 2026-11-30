-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.split_idempotent_of_square_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:07:29.365165+00:00
-- url     : https://prove2.me/submissions/4949165b-f750-4a73-af1c-f7c0e5dd608b

import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Theorems.hex_08.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_hensel_sqrt_completion_integers
import Theorems.hex_5c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_maximal_ideal_completion_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (α : 𝓞 E) (a b : 𝓞 F)
    (hσ : σ (α : E) = -(α : E)) (ha : (α : E) * α = algebraMap F E (a : F))
    (hab : b * b - a ∈ v.asIdeal) (hb : b ∉ v.asIdeal) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    ∃ e ∈ intV E v, e * e = e ∧ sigR σ (v.adicCompletion F) e = 1 - e := by
  have hm := mem_maximal_ideal_completion_iff (K := F) v
  have hab' : algebraMap (𝓞 F) (v.adicCompletionIntegers F) b * algebraMap (𝓞 F) (v.adicCompletionIntegers F) b -
      algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈ maximalIdeal (v.adicCompletionIntegers F) := by
    rw [← map_mul, ← map_sub, hm]
    exact hab
  have h2b : (2 : 𝓞 F) * b ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim h2 hb
  have hu : IsUnit (2 * algebraMap (𝓞 F) (v.adicCompletionIntegers F) b) := by
    rw [← notMem_maximalIdeal]
    have : (2 : v.adicCompletionIntegers F) * algebraMap (𝓞 F) (v.adicCompletionIntegers F) b =
        algebraMap (𝓞 F) (v.adicCompletionIntegers F) (2 * b) := by rw [map_mul, map_ofNat]
    rw [this, hm]
    exact h2b
  obtain ⟨r, hr, hrb⟩ := hensel_sqrt_completion_integers v _ _ hab' hu
  have hur : IsUnit (2 * r) := by
    rw [← notMem_maximalIdeal]
    intro h
    apply notMem_maximalIdeal.2 hu
    have : 2 * algebraMap (𝓞 F) (v.adicCompletionIntegers F) b =
        2 * r - 2 * (r - algebraMap (𝓞 F) (v.adicCompletionIntegers F) b) := by ring
    rw [this]
    exact sub_mem h (Ideal.mul_mem_left _ _ hrb)
  obtain ⟨s, hs⟩ := hur.exists_right_inv
  set φ := (v.adicCompletionIntegers F).subtype
  set H : v.adicCompletion F := φ (r * s)
  set Y : v.adicCompletion F := φ s
  set A : v.adicCompletion F := algebraMap F (v.adicCompletion F) (a : F)
  have hA : φ (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a) = A := rfl
  have hH2 : 2 * H = 1 := by
    have : (2 : v.adicCompletionIntegers F) * (r * s) = 1 := by rw [← hs]; ring
    have := congrArg φ this
    rwa [map_mul, map_ofNat, map_one] at this
  have hAY : A * (Y * Y) = H * H := by
    have : algebraMap (𝓞 F) (v.adicCompletionIntegers F) a * (s * s) = (r * s) * (r * s) := by
      rw [← hr]; ring
    have := congrArg φ this
    rwa [map_mul, map_mul, hA] at this
  have hR : ∀ y : v.adicCompletionIntegers F, ((1 : E) ⊗ₜ[F] (φ y)) ∈ intV E v := fun y =>
    Subring.subset_closure (Or.inr ⟨⟨y, y.2⟩, rfl⟩)
  have hL : ((α : E) ⊗ₜ[F] (1 : v.adicCompletion F)) ∈ intV E v :=
    Subring.subset_closure (Or.inl ⟨⟨(α : E), ⟨α, rfl⟩⟩, rfl⟩)
  have hαα : ((α : E) * α) ⊗ₜ[F] (Y * Y) = (1 : E) ⊗ₜ[F] (A * (Y * Y)) := by
    rw [ha, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]
  refine ⟨(1 : E) ⊗ₜ[F] H + (α : E) ⊗ₜ[F] Y, ?_, ?_, ?_⟩
  · refine add_mem (hR _) ?_
    have : (α : E) ⊗ₜ[F] Y = ((α : E) ⊗ₜ[F] (1 : v.adicCompletion F)) * ((1 : E) ⊗ₜ[F] Y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this]
    exact mul_mem hL (hR _)
  · have h1 : H * H + A * (Y * Y) = H := by linear_combination H * hH2 + hAY
    have h3 : H * Y + Y * H = Y := by linear_combination Y * hH2
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hαα]
    calc _ = (1 : E) ⊗ₜ[F] (H * H + A * (Y * Y)) + (α : E) ⊗ₜ[F] (H * Y + Y * H) := by
          simp only [TensorProduct.tmul_add]; abel
      _ = _ := by rw [h1, h3]
  · have h1 : (1 : v.adicCompletion F) = H + H := by linear_combination -hH2
    have hs1 : sigR σ (v.adicCompletion F) ((1 : E) ⊗ₜ[F] H + (α : E) ⊗ₜ[F] Y) =
        (1 : E) ⊗ₜ[F] H - (α : E) ⊗ₜ[F] Y := by
      simp only [sigR, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_add, Algebra.TensorProduct.map_tmul,
        map_one, AlgHom.id_apply, hσ, TensorProduct.neg_tmul, sub_eq_add_neg]
    rw [hs1, Algebra.TensorProduct.one_def]
    conv_rhs => rw [h1]
    rw [TensorProduct.tmul_add]
    abel
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
