-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.normOneGen_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:28:46.883177+00:00
-- url     : https://prove2.me/submissions/991f7a70-acd7-47f4-a563-11d723b9b83d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c5.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotent
import Theorems.hex_db.hex_5c.Thm_GlobalTheory_CompanionTheory_SaGen_NormOneSplit_normOneGen_of_idem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory.CompanionTheory.SaGen.NormOneSplit
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [Field K] [Algebra F K] (e : K ⊗[F] E), e * e = e → e + sigR K σ e = 1 → e * sigR K σ e = 0 → NormOneGen (sigR K σ) := by
  intro F E _ _ _ _ _ σ hcm K _ _ e he hs hz
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hrank : Module.finrank K (K ⊗[F] E) = 2 := by
    rw [Module.finrank_baseChange]; exact hcm.2.2.1
  haveI : Nontrivial (K ⊗[F] E) := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hK : ∀ a : K, sigR K σ (algebraMap K (K ⊗[F] E) a) = algebraMap K (K ⊗[F] E) a := by
    intro a
    simp [sigR, Algebra.TensorProduct.algebraMap_apply]
  refine normOneGen_of_idem (K := K) (sigR K σ) hK e he hs hz ?_
  set f := sigR K σ e with hf
  have he0 : e ≠ 0 := by
    intro h
    have hf0 : f = 0 := by rw [hf, h, map_zero]
    rw [h, hf0, add_zero] at hs
    exact zero_ne_one hs
  have hf0 : f ≠ 0 := by
    intro h
    have h1 : e = 1 := by rw [h, add_zero] at hs; exact hs
    have : f = 1 := by rw [hf, h1, map_one]
    rw [this] at h
    exact one_ne_zero h
  have hff : f * f = f := by rw [hf, ← map_mul, he]
  have hli : LinearIndependent K ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Algebra.smul_def, Algebra.smul_def] at hst
    have h1 : algebraMap K (K ⊗[F] E) s * e = 0 := by
      linear_combination e * hst - algebraMap K (K ⊗[F] E) s * he - algebraMap K (K ⊗[F] E) t * hz
    have h2 : algebraMap K (K ⊗[F] E) t * f = 0 := by
      linear_combination f * hst - algebraMap K (K ⊗[F] E) s * hz - algebraMap K (K ⊗[F] E) t * hff
    have key : ∀ (x : K) (y : K ⊗[F] E), y ≠ 0 → algebraMap K (K ⊗[F] E) x * y = 0 → x = 0 := by
      intro x y hy hxy
      by_contra hx
      apply hy
      calc y = algebraMap K (K ⊗[F] E) (x⁻¹ * x) * y := by rw [inv_mul_cancel₀ hx, map_one, one_mul]
        _ = algebraMap K (K ⊗[F] E) x⁻¹ * (algebraMap K (K ⊗[F] E) x * y) := by rw [map_mul]; ring
        _ = 0 := by rw [hxy, mul_zero]
    exact ⟨key s e he0 h1, key t f hf0 h2⟩
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp [hrank])
  intro r
  have hr : r ∈ Submodule.span K (Set.range ![e, f]) := by rw [htop]; trivial
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hr
  obtain ⟨a, b, hab⟩ := hr
  exact ⟨a, b, by rw [← hab, Algebra.smul_def, Algebra.smul_def]⟩
end GlobalTheory.CompanionTheory.SaGen
