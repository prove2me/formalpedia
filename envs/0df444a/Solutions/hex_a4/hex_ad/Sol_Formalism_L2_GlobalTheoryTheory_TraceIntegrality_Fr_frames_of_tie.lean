-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.frames_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:36:14.344239+00:00
-- url     : https://prove2.me/submissions/1061a901-d717-4d7e-919c-e66d2eb4351e

import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Theorems.hex_03.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_mem_crdLat
import Theorems.hex_45.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_isLat_crd
import Theorems.hex_9f.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_matOf_mulVec
import Theorems.hex_ba.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_UJ_of_hform
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_90.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClassTie_eq_of_mul
import Theorems.hex_a1.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ColLevel_eq_of_mul
import Theorems.hex_2f.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_bc_mem_UPts
import Theorems.hex_fc.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_frames_core
import Theorems.hex_38.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dualSub_eq
import Theorems.hex_ce.hex_8f.Thm_Formalism_L2_Herm_crdLat_dual
import Theorems.hex_ec.hex_17.Thm_Formalism_L2_Herm_hT_crd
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
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
theorem _root_.solution {hc : CMData F E} {S : HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Af F))} {cls : Type} {stab : cls → Type} [∀ c, Group (stab c)]
    {lat : cls → Submodule (𝓞 E) S.V} (X : ClassTie hc S Lb U stab lat)
    (hLbd : IsLat (dualL hc S Lb)) (hΔ : ∀ c, Submodule.IsLattice E (Formalism.HermitianLatticesTheory.dual S.hT (lat c)))
    (M : ℕ) (hM : M ≠ 0) (hgen : GenMod (dualL hc S Lb) M)
    (hU : ∀ k : GL (Fin S.rank) 𝒜, k ∈ UAf hc S →
      (∀ u, u ∈ hat F Lb ↔ (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u ∈ hat F Lb) →
      (∀ u ∈ hat F (dualL hc S Lb), ∃ z ∈ hat F (dualL hc S Lb),
        (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u - u = (M : 𝒜) • z) → k ∈ U) :
    ∃ e : cls → Fin S.rank → S.V, (∀ c a, e c a ∈ Formalism.MainNotions.flipTwoThree.dualSub S (lat c)) ∧
      ∀ c c', Formalism.MainNotions.flipTwoThree.SameCls S M (lat c) (lat c') (e c) (e c') → c = c' := by
  obtain ⟨b, hb, hgen⟩ := hgen
  have hΔ' : ∀ c, IsLat (dl hc.sig S.gram (crdLat S (lat c))) := by
    intro c
    have := isLat_crd S _ (hΔ c)
    rwa [crdLat_dual hc] at this
  obtain ⟨e, he, hsep⟩ := frames_core (F := F) hc.sig S.gram Lb hLbd (fun c => crdLat S (lat c)) hΔ'
    (fun c => (X.y c : GL (Fin S.rank) 𝒜)) (fun c => (X.y c).2) (fun c u => X.y_lat c u) M hM b hb hgen
  have hmemd : ∀ (L : Submodule (𝓞 E) S.V) (x : Fin S.rank → E),
      x ∈ dl hc.sig S.gram (crdLat S L) ↔ (crd S).symm x ∈ Formalism.HermitianLatticesTheory.dual S.hT L := by
    intro L x
    rw [← mem_crdLat]
    show x ∈ dualL hc S (crdLat S L) ↔ _
    rw [← crdLat_dual hc]
  refine ⟨fun c a => (crd S).symm (e c a), fun c a => ?_, ?_⟩
  · rw [dualSub_eq]
    exact (hmemd _ _).1 (he c a)
  rintro c c' ⟨γ, hγ, hL, hz⟩
  set G := matOf S γ with hGdef
  have hG : G ∈ UJ (hc.sig : E →+* E) S.gram := by
    refine UJ_of_hform _ _ G fun u w => ?_
    rw [matOf_mulVec, matOf_mulVec, ← hT_crd hc, hγ, hT_crd hc]
    simp
  have hΛ : ∀ x, x ∈ crdLat S (lat c) ↔ (G : Matrix (Fin S.rank) (Fin S.rank) E) *ᵥ x ∈ crdLat S (lat c') := by
    intro x
    rw [mem_crdLat, mem_crdLat, matOf_mulVec, LinearEquiv.symm_apply_apply]
    exact hL _
  have hGe : ∀ a, ∃ w ∈ dl hc.sig S.gram (crdLat S (lat c')),
      (G : Matrix (Fin S.rank) (Fin S.rank) E) *ᵥ e c a - e c' a = (M : E) • w := by
    intro a
    obtain ⟨z, hzm, hze⟩ := hz a
    refine ⟨crd S z, (hmemd _ _).2 ?_, ?_⟩
    · rw [LinearEquiv.symm_apply_apply]
      have h := hzm
      rw [dualSub_eq] at h
      exact h
    · rw [matOf_mulVec]
      have := congrArg (crd S) hze
      rw [map_sub, LinearEquiv.apply_symm_apply, map_smul] at this
      exact this
  obtain ⟨k, hkU, hst, hcg, hyk⟩ := hsep c c' G hG hΛ hGe
  have hkUU := hU k hkU hst hcg
  refine Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClassTie.eq_of_mul X ⟨bc (inclE (F := F) (Af F)) G, bc_mem_UPts hc.sig S.gram G hG⟩
    ⟨k⁻¹, inv_mem hkU⟩ ?_ (inv_mem hkUU) ?_
  · exact Subgroup.mem_subgroupOf.2 ⟨G, hG, rfl⟩
  · exact Subtype.ext hyk
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
