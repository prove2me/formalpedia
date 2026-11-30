-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.e_exists_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:17.877187+00:00
-- url     : https://prove2.me/submissions/8a6b27a3-0c19-4a2c-ba44-454ec2b89b0d

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_c2.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HInd
import Theorems.hex_c8.hex_20.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_card_pi
import Theorems.hex_c8.hex_5c.Thm_Formalism_MainNotions_LatticeGluingRadicals_exists_congruent_unit_scalar
import Theorems.hex_25.hex_98.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_s_x_UU
import Theorems.hex_4c.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_frame_difference_mem_double_span
import Theorems.hex_9b.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_key
import Theorems.hex_fb.hex_5b.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_unitri
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {g : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hg : 0 < g) (hz : IsLift Λ F)
    (hc : IsFixedConv Λ g F) (hT : IsTerm Λ g F F') :
    ∃ K : AddSubgroup (BQ Λ F F'), (∀ x ∈ K, g • x = 0) ∧
      (Nat.card K : ℝ) = NE (E := E) g ^ (r + 1) := by
  obtain ⟨hz', ⟨ξ, hξ⟩, hG⟩ := hT
  have hI : HInd F F' := a_HInd F F' hG
  have hU : UUE Λ F F' = U2 F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  obtain ⟨s, hs1, hsx, hsf, hsf'⟩ := exists_congruent_unit_scalar hg hz hc hξ
  have hex : ∀ b, ∃ lam ∈ Λ, (g : 𝓞 E) • lam = s • frameDifference F F' ξ b := by
    intro b
    have := hsx b
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at this
    exact this
  choose lam hlamΛ hlam using hex
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg.ne'
  have hlamU : ∀ b, lam b ∈ UUE Λ F F' := by
    intro b
    have h2 : (g : E)⁻¹ • (((g : 𝓞 E)) • lam b) = lam b := by
      rw [← IsScalarTower.algebraMap_smul E (g : 𝓞 E) (lam b), smul_smul]
      simp [hgE]
    rw [← h2, hlam, hU]
    exact (U2 F F').smul_mem _ ((toO S (U2 F F')).smul_mem s (frame_difference_mem_double_span ξ b))
  let w : Fin (r + 1) → BLat Λ F F' := fun b => ⟨lam b, hlamΛ b, hlamU b⟩
  let Φ : (Fin (r + 1) → 𝓞 E) →ₗ[𝓞 E] BQ Λ F F' :=
    Fintype.linearCombination (𝓞 E) (fun b => ((UU Λ F F').comap (BLat Λ F F').subtype).mkQ (w b))
  have hΦ : ∀ c, Φ c = 0 ↔ ∑ b, c b • lam b ∈ UU Λ F F' := by
    intro c
    have e1 : Φ c = ((UU Λ F F').comap (BLat Λ F F').subtype).mkQ (∑ b, c b • w b) := by
      simp only [Φ, Fintype.linearCombination_apply, map_sum, map_smul]
    rw [e1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp [w]
  have hker : LinearMap.ker Φ =
      Submodule.pi Set.univ
        (fun _ : Fin (r + 1) => (Ideal.span {(g : 𝓞 E)} : Submodule (𝓞 E) (𝓞 E))) := by
    ext c
    rw [LinearMap.mem_ker, hΦ, Submodule.mem_pi]
    constructor
    · intro hu b _
      refine e_unitri ξ hξ.1 hξ.2.1 _ c (fun a => e_key hg hz hz' hc hI ξ hs1 c _ hu ?_ a) b
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_comm (g : 𝓞 E), hlam, smul_comm s]
    · intro h
      refine Submodule.sum_mem _ fun b _ => ?_
      obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 (h b trivial)
      rw [← hc', mul_smul, hlam]
      exact Submodule.smul_mem _ _ (e_s_x_UU hz hz' hsf hsf' ξ b)
  refine ⟨(LinearMap.range Φ).toAddSubgroup, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    rw [← map_nsmul, ← LinearMap.mem_ker, hker, Submodule.mem_pi]
    intro b _
    rw [Ideal.mem_span_singleton']
    exact ⟨c b, by simp [mul_comm]⟩
  · rw [← e_card_pi (E := E) g (r + 1)]
    congr 1
    exact Nat.card_congr
      ((Φ.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker)).toEquiv)
end Formalism.MainNotions.LatticeGluingRadicals
