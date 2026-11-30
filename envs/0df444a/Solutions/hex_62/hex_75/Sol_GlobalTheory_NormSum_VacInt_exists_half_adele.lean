-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.exists_half_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:23:17.567215+00:00
-- url     : https://prove2.me/submissions/197865f8-c95b-4666-ab01-e7a02fe0f074

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_NormSum_VacInt_exists_half
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_NormSum_VacInt_pr_prime
import Theorems.hex_a4.hex_32.Thm_GlobalTheory_NormSum_VacInt_prV_sig
import Theorems.hex_5d.hex_5f.Thm_GlobalTheory_NormSum_VacInt_exists_asm
import Theorems.hex_f4.hex_af.Thm_GlobalTheory_NormSum_VacInt_prV_unif
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {E : Type} [Field E] [NumberField E]
local notation "𝒜" => E ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution (c : E ≃ₐ[ℚ] E) (hcc : c * c = 1) (P : ℕ → Prop)
    (h : ∀ q : ℕ, q.Prime → P q → ∀ I : Ideal (𝓞 E), I.IsPrime → (q : 𝓞 E) ∈ I → c • I ≠ I) :
    ∃ a ∈ 𝒮, ∃ r ∈ 𝒮, ∃ s ∈ 𝒮, eps E P * a = a ∧ a * sigR (c : E →ₐ[ℚ] E) 𝔸 a = (1 : E) ⊗ₜ[ℚ] unif * r ∧
      a + sigR (c : E →ₐ[ℚ] E) 𝔸 a = eps E P + (1 : E) ⊗ₜ[ℚ] unif * s := by
  classical
  have loc : ∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ a r s : 𝓞 E, (¬ P (pr v) → a = 0) ∧ a * c • a = pr v * r ∧
      a + c • a = (if P (pr v) then 1 else 0) + pr v * s := by
    intro v
    by_cases hv : P (pr v)
    · obtain ⟨a, r, s, h1, h2⟩ := exists_half c hcc (pr_prime v).ne_zero (h _ (pr_prime v) hv)
      exact ⟨a, r, s, fun h => absurd hv h, h1, by rw [if_pos hv, h2]⟩
    · exact ⟨0, 0, 0, fun _ => rfl, by simp, by simp [hv]⟩
  choose a r s h0 h1 h2 using loc
  obtain ⟨a', ha', ha⟩ := exists_asm a
  obtain ⟨r', hr', hr⟩ := exists_asm r
  obtain ⟨s', hs', hs⟩ := exists_asm s
  have hσ : ∀ v, prV (E := E) v (sigR (c : E →ₐ[ℚ] E) 𝔸 a') =
      inclE (F := ℚ) (v.adicCompletion ℚ) ((c • a v : 𝓞 E) : E) := fun v => by
    rw [prV_sig, ha]; rfl
  refine ⟨a', ha', r', hr', s', hs', ext_prV fun v => ?_, ext_prV fun v => ?_, ext_prV fun v => ?_⟩
  · rw [map_mul, prV_eps]
    split_ifs with hv
    · rw [one_mul]
    · rw [ha, h0 v hv]; simp
  · have := congrArg ((inclE (F := ℚ) (v.adicCompletion ℚ)).comp (algebraMap (𝓞 E) E)) (h1 v)
    rw [map_mul, map_mul, map_natCast] at this
    rw [map_mul, map_mul, hσ, ha, hr, prV_unif]
    exact this
  · have := congrArg ((inclE (F := ℚ) (v.adicCompletion ℚ)).comp (algebraMap (𝓞 E) E)) (h2 v)
    rw [map_add, map_add, map_mul, map_natCast, apply_ite ((inclE (F := ℚ) (v.adicCompletion ℚ)).comp _),
      map_one, map_zero] at this
    rw [map_add, map_add, map_mul, hσ, ha, hs, prV_unif, prV_eps]
    exact this
end GlobalTheory.NormSum.VacInt
