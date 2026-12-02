-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.Mod.modul_eqT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:35.343139+00:00
-- url     : https://prove2.me/submissions/8853e8a3-e0e5-4e2c-8450-2ae6cde06477

import Definitions.hex_7f.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_HaarEqOneOfSq
import Definitions.hex_36.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetOfInjectiveEndo
import Definitions.hex_34.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_ModulEqT
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_df.hex_64.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_le
import Theorems.hex_eb.hex_c8.Thm_GroundTheory_Automorphic_GLnLocal_conj_mem_congruenceSubgroup
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_8d.hex_40.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_BModbound_memK__a6a9dbfed7f9
import Theorems.hex_ac.hex_6e.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_det_C_sq
import Theorems.hex_bd.hex_0a.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_haar_eq_one_of_sq
import Theorems.hex_89.hex_70.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_Bz_conj
import Theorems.hex_53.hex_9e.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_Bz_mul
import Theorems.hex_f7.hex_cd.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_Gz_inv
import Theorems.hex_68.hex_56.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_adL_adL_inv
import Theorems.hex_a9.hex_ee.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_adL_inv_adL
import Theorems.hex_38.hex_06.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_comm_of_mem_cS
import Theorems.hex_66.hex_de.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_conj_sub_one
import Theorems.hex_0c.hex_2c.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_det_ofInjectiveEndo
import Theorems.hex_c8.hex_7f.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_ent_integral
import Theorems.hex_4a.hex_6b.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_ent_mul
import Theorems.hex_a6.hex_5d.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_exists_level
import Theorems.hex_44.hex_11.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_exists_unit
import Theorems.hex_d0.hex_5b.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_isClosed_Gz
import Theorems.hex_e2.hex_77.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_memK
import Theorems.hex_7c.hex_b2.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_C_iff
import Theorems.hex_f2.hex_ba.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_Gz_iff
import Theorems.hex_b0.hex_4d.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_cj
import Theorems.hex_7c.hex_ce.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_cj_iff_exists
import Theorems.hex_61.hex_a8.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_lat
import Theorems.hex_de.hex_5b.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_stab_iff
import Theorems.hex_a5.hex_39.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_relIndex_eq
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Mod
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Orb.Mod
theorem _root_.solution (hratio : RatioP k n) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z)
    (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (hτ : IsTau Z τ)
    (c : Matrix (Fin n) (Fin n) k) (hc : c ∈ Z) (p : Sp k n) (hp : p.1 ∈ Bz Z)
    (g : GL (Fin n) k) (hg : g ∈ Gz Z) (t : k) (ht : t ≠ 0)
    (hgx : g.val * (p.1 - c) * g⁻¹.val = t • (p.1 - c)) (hgv : g.val *ᵥ p.2 = p.2) :
    ∃ (K L : Subgroup (GL (Fin n) k)) (u : kˣ),
      (u : k) = LinearMap.det ((adL g).restrict (cS_inv Z (p.1 - c) p.2 g hg t ht hgx hgv)) ∧
      K ≤ GzS Z ∧ IsOpen (((↑) : GzS Z → GL (Fin n) k) ⁻¹' (K : Set (GL (Fin n) k))) ∧
      IsCompact (K : Set (GL (Fin n) k)) ∧
      IsOpen (((↑) : GzS Z → GL (Fin n) k) ⁻¹' (L : Set (GL (Fin n) k))) ∧
      L ≤ K ⊓ K.map (MulAut.conj g).toMonoidHom ∧ L.Normal' K ∧
      L.Normal' (K.map (MulAut.conj g).toMonoidHom) ∧
      modul (stab Z p) K L g = (GlobalTheory.SplitWeil.nabs k u)⁻¹ := by
  classical
  obtain ⟨m, hm1, hlev⟩ := exists_level (k := k) (n := n) g
  set x := p.1 - c with hxdef
  set v := p.2 with hvdef
  set γ : ValueGroupWithZero k := valuation k (uniformizer k : k) ^ m with hγdef
  have hγ0 : γ ≠ 0 := pow_ne_zero _ (valuation_uniformizer_ne_zero k)
  set C := (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))).toSubmodule with hCdef
  set K : Subgroup (GL (Fin n) k) := congruenceSubgroup k n m ⊓ GzS Z with hKdef
  set K' := K.map (MulAut.conj g).toMonoidHom with hK'def
  set S := stab Z p with hSdef
  set I := lat C γ with hIdef
  set I' := cj g I with hI'def
  set Is := lat (cS Z x v) γ with hIsdef
  set I's := cj g Is with hI'sdef
  have hcZ : c ∈ Bz Z := fun a ha => hZ.1 a ha c hc
  have hcu : ∀ u : GL (Fin n) k, u ∈ Gz Z → u.val * c = c * u.val := fun u hu => (hu c hc).symm
  have hginv : g⁻¹ ∈ Gz Z := Gz_inv Z hg
  have hgx' : g⁻¹.val * x * g⁻¹⁻¹.val = t⁻¹ • x := by
    rw [inv_inv]
    have h1 : g⁻¹.val * (g.val * x * g⁻¹.val) * g.val = x := adL_inv_adL g x
    rw [hgx, Matrix.mul_smul, Matrix.smul_mul] at h1
    calc g⁻¹.val * x * g.val = t⁻¹ • (t • (g⁻¹.val * x * g.val)) := by
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • x := by rw [h1]
  have hgv' : g⁻¹.val *ᵥ v = v := by
    conv_lhs => rw [← hgv]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hSg : ∀ y, y ∈ cS Z x v ↔ g⁻¹.val * y * g.val ∈ cS Z x v := by
    intro y
    constructor
    · intro hy
      have := cS_inv Z x v g⁻¹ hginv t⁻¹ (inv_ne_zero ht) hgx' hgv' y hy
      rwa [adL_apply, inv_inv] at this
    · intro hy
      have := cS_inv Z x v g hg t ht hgx hgv _ hy
      rwa [adL_apply, adL_adL_inv] at this
  have mK : ∀ u : GL (Fin n) k, u ∈ K ↔ u.val - 1 ∈ I := memK Z m hm1
  have mK' : ∀ u : GL (Fin n) k, u ∈ K' ↔ u.val - 1 ∈ I' := by
    intro u
    rw [memK', mK, mem_cj, conj_sub_one]
  have mL : ∀ u : GL (Fin n) k, u ∈ K ⊓ K' ↔ u.val - 1 ∈ I ⊓ I' := by
    intro u
    rw [Subgroup.mem_inf, AddSubgroup.mem_inf, mK, mK']
  have mIs : ∀ y, y ∈ Is ↔ y ∈ I ∧ y ∈ cS Z x v := by
    intro y
    rw [mem_lat, mem_lat, mem_C_iff]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have mI's : ∀ y, y ∈ I's ↔ y ∈ I' ∧ y ∈ cS Z x v := by
    intro y
    rw [mem_cj, mem_cj, mIs, ← hSg]
  have hIB : ∀ y ∈ I, y ∈ Bz Z := fun y hy => (mem_C_iff Z y).1 (mem_lat.1 hy).1
  have hI'B : ∀ y ∈ I', y ∈ Bz Z := fun y hy => by
    have := Bz_conj Z hg (hIB _ (mem_cj.1 hy))
    rwa [adL_adL_inv] at this
  have mKS : ∀ u : GL (Fin n) k, u ∈ K ⊓ S ↔ u.val - 1 ∈ Is := by
    intro u
    rw [Subgroup.mem_inf, mIs, mK]
    constructor
    · rintro ⟨h1, h2⟩
      have hG : u ∈ Gz Z := (mem_Gz_iff Z u).2 (hIB _ h1)
      exact ⟨h1, (mem_stab_iff Z c p u (hcu u hG) (hIB _ h1)).1 h2⟩
    · rintro ⟨h1, h2⟩
      have hG : u ∈ Gz Z := (mem_Gz_iff Z u).2 (hIB _ h1)
      exact ⟨h1, (mem_stab_iff Z c p u (hcu u hG) (hIB _ h1)).2 h2⟩
  have mK'S : ∀ u : GL (Fin n) k, u ∈ K' ⊓ S ↔ u.val - 1 ∈ I's := by
    intro u
    rw [Subgroup.mem_inf, mI's, mK']
    constructor
    · rintro ⟨h1, h2⟩
      have hG : u ∈ Gz Z := (mem_Gz_iff Z u).2 (hI'B _ h1)
      exact ⟨h1, (mem_stab_iff Z c p u (hcu u hG) (hI'B _ h1)).1 h2⟩
    · rintro ⟨h1, h2⟩
      have hG : u ∈ Gz Z := (mem_Gz_iff Z u).2 (hI'B _ h1)
      exact ⟨h1, (mem_stab_iff Z c p u (hcu u hG) (hI'B _ h1)).2 h2⟩
  have mLS : ∀ u : GL (Fin n) k, u ∈ K ⊓ K' ⊓ S ↔ u.val - 1 ∈ Is ⊓ I's := by
    intro u
    rw [AddSubgroup.mem_inf, ← mKS, ← mK'S]
    simp only [Subgroup.mem_inf]
    tauto
  have sI : ∀ y ∈ I, ∃ u : GL (Fin n) k, u.val = 1 + y := fun y hy => by
    obtain ⟨u, -, hu⟩ := exists_unit (k := k) m hm1 y (mem_lat.1 hy).2
    exact ⟨u, hu⟩
  have sI' : ∀ y ∈ I', ∃ u : GL (Fin n) k, u.val = 1 + y := fun y hy => by
    obtain ⟨u, hu⟩ := sI _ (mem_cj.1 hy)
    refine ⟨g * u * g⁻¹, ?_⟩
    rw [Units.val_mul, Units.val_mul, hu, mul_add, add_mul, mul_one, Units.mul_inv, adL_adL_inv]
  have hmulJ : ∀ u : GL (Fin n) k, u ∈ Gz Z → u ∈ integralGL k n → g⁻¹ * u * g ∈ integralGL k n →
      ∀ y ∈ I ⊓ I', u.val * y ∈ I ⊓ I' := by
    intro u hG h1 h2 y hy
    rw [AddSubgroup.mem_inf] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨mem_lat.2 ⟨(mem_C_iff Z _).2 (Bz_mul Z hG (hIB _ hy1)), ent_mul (ent_integral h1) (mem_lat.1 hy1).2⟩, ?_⟩
    rw [mem_cj] at hy2 ⊢
    have e : g⁻¹.val * (u.val * y) * g.val = (g⁻¹ * u * g).val * (g⁻¹.val * y * g.val) := by
      simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
    rw [e]
    have hw : g⁻¹ * u * g ∈ GzS Z := (GzS Z).mul_mem ((GzS Z).mul_mem hginv hG) hg
    exact mem_lat.2 ⟨(mem_C_iff Z _).2 (Bz_mul Z hw (hIB _ hy2)), ent_mul (ent_integral h2) (mem_lat.1 hy2).2⟩
  have hmulJs : ∀ u : GL (Fin n) k, u ∈ Gz Z → u.val * x = x * u.val → u ∈ integralGL k n →
      g⁻¹ * u * g ∈ integralGL k n → ∀ y ∈ Is ⊓ I's, u.val * y ∈ Is ⊓ I's := by
    intro u hG hux h1 h2 y hy
    rw [AddSubgroup.mem_inf, mIs, mI's] at hy ⊢
    have hJ := hmulJ u hG h1 h2 y (AddSubgroup.mem_inf.2 ⟨hy.1.1, hy.2.1⟩)
    rw [AddSubgroup.mem_inf] at hJ
    have hS : u.val * y ∈ cS Z x v := by
      obtain ⟨⟨hyB, hyx⟩, hyv⟩ := hy.1.2
      refine ⟨⟨Bz_mul Z hG hyB, ?_⟩, ?_⟩
      · rw [mul_assoc, hyx, ← mul_assoc, hux, mul_assoc]
      · rw [← mulVec_mulVec, hyv, mulVec_zero]
    exact ⟨⟨hJ.1, hS⟩, ⟨hJ.2, hS⟩⟩
  have hKint : ∀ u ∈ K, u ∈ Gz Z ∧ u ∈ integralGL k n ∧ g⁻¹ * u * g ∈ integralGL k n := fun u hu =>
    ⟨hu.2, congruenceSubgroup_le k n m hu.1, (hlev u hu.1).1⟩
  have hK'int : ∀ u ∈ K', u ∈ Gz Z ∧ u ∈ integralGL k n ∧ g⁻¹ * u * g ∈ integralGL k n := by
    intro u hu
    have hu' : g⁻¹ * u * g ∈ K := (memK' K g u).1 hu
    have e : g * (g⁻¹ * u * g) * g⁻¹ = u := by group
    refine ⟨?_, ?_, congruenceSubgroup_le k n m hu'.1⟩
    · rw [← e]
      exact (GzS Z).mul_mem ((GzS Z).mul_mem hg hu'.2) hginv
    · rw [← e]
      exact (hlev _ hu'.1).2
  have hmK : ∀ u ∈ K, ∀ y ∈ I ⊓ I', u.val * y ∈ I ⊓ I' := fun u hu =>
    hmulJ u (hKint u hu).1 (hKint u hu).2.1 (hKint u hu).2.2
  have hmK' : ∀ u ∈ K', ∀ y ∈ I ⊓ I', u.val * y ∈ I ⊓ I' := fun u hu =>
    hmulJ u (hK'int u hu).1 (hK'int u hu).2.1 (hK'int u hu).2.2
  have hmKS : ∀ u ∈ K ⊓ S, ∀ y ∈ Is ⊓ I's, u.val * y ∈ Is ⊓ I's := fun u hu =>
    hmulJs u (hKint u hu.1).1 (comm_of_mem_cS Z x v u ((mIs _).1 ((mKS u).1 hu)).2)
      (hKint u hu.1).2.1 (hKint u hu.1).2.2
  have hmK'S : ∀ u ∈ K' ⊓ S, ∀ y ∈ Is ⊓ I's, u.val * y ∈ Is ⊓ I's := fun u hu =>
    hmulJs u (hK'int u hu.1).1 (comm_of_mem_cS Z x v u ((mI's _).1 ((mK'S u).1 hu)).2)
      (hK'int u hu.1).2.1 (hK'int u hu.1).2.2
  have e1 : (K ⊓ K').relIndex K = (I ⊓ I').relIndex I :=
    relIndex_eq I (I ⊓ I') K (K ⊓ K') inf_le_left mK mL sI hmK
  have e2 : (K ⊓ K').relIndex K' = (I ⊓ I').relIndex I' :=
    relIndex_eq I' (I ⊓ I') K' (K ⊓ K') inf_le_right mK' mL sI' hmK'
  have e3 : (K ⊓ K' ⊓ S).relIndex (K ⊓ S) = (Is ⊓ I's).relIndex Is :=
    relIndex_eq Is (Is ⊓ I's) (K ⊓ S) (K ⊓ K' ⊓ S) inf_le_left mKS mLS
      (fun y hy => sI y ((mIs y).1 hy).1) hmKS
  have e4 : (K ⊓ K' ⊓ S).relIndex (K' ⊓ S) = (Is ⊓ I's).relIndex I's :=
    relIndex_eq I's (Is ⊓ I's) (K' ⊓ S) (K ⊓ K' ⊓ S) inf_le_right mK'S mLS
      (fun y hy => sI' y ((mI's y).1 hy).1) hmK'S
  have hCinv := cC_inv Z g hg
  have hSinv := cS_inv Z x v g hg t ht hgx hgv
  obtain ⟨nC1, -, rC⟩ := hratio C γ hγ0 (LinearEquiv.ofInjectiveEndo _ (adL_restrict_inj g C hCinv)) I I'
    (fun y => mem_lat) (mem_cj_iff_exists g C hCinv γ)
  obtain ⟨nS1, nS2, rS⟩ := hratio (cS Z x v) γ hγ0
    (LinearEquiv.ofInjectiveEndo _ (adL_restrict_inj g _ hSinv)) Is I's
    (fun y => mem_lat) (mem_cj_iff_exists g _ hSinv γ)
  have dC : distribHaarChar k (LinearEquiv.det (LinearEquiv.ofInjectiveEndo _ (adL_restrict_inj g C hCinv))) = 1 :=
    haar_eq_one_of_sq _
      (Units.ext (by rw [Units.val_pow_eq_pow_val, det_ofInjectiveEndo, Units.val_one]; exact det_C_sq Z τ hτ g hg))
  rw [dC, NNReal.coe_one] at rC
  refine ⟨K, K ⊓ K', LinearEquiv.det (LinearEquiv.ofInjectiveEndo _ (adL_restrict_inj g _ hSinv)),
    det_ofInjectiveEndo g _ hSinv, inf_le_right, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · have : ((↑) : GzS Z → GL (Fin n) k) ⁻¹' (K : Set (GL (Fin n) k)) =
        ((↑) : GzS Z → GL (Fin n) k) ⁻¹' (congruenceSubgroup k n m : Set (GL (Fin n) k)) := by
      ext h
      simp only [Set.mem_preimage, SetLike.mem_coe, hKdef, Subgroup.mem_inf]
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, h.2⟩⟩
    rw [this]
    exact (isOpen_congruenceSubgroup k n m).preimage continuous_subtype_val
  · rw [hKdef, Subgroup.coe_inf]
    exact (isCompact_congruenceSubgroup k n m).inter_right (isClosed_Gz Z)
  · have : ((↑) : GzS Z → GL (Fin n) k) ⁻¹' ((K ⊓ K' : Subgroup (GL (Fin n) k)) : Set (GL (Fin n) k)) =
        ((↑) : GzS Z → GL (Fin n) k) ⁻¹' (congruenceSubgroup k n m : Set (GL (Fin n) k)) ∩
          (fun h : GzS Z => g⁻¹ * (h : GL (Fin n) k) * g) ⁻¹' (congruenceSubgroup k n m : Set (GL (Fin n) k)) := by
      ext h
      have h2 : g⁻¹ * (h : GL (Fin n) k) * g ∈ GzS Z := (GzS Z).mul_mem ((GzS Z).mul_mem hginv h.2) hg
      simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, Subgroup.mem_inf]
      rw [memK', hKdef, Subgroup.mem_inf, Subgroup.mem_inf]
      exact ⟨fun hh => ⟨hh.1.1, hh.2.1⟩, fun hh => ⟨⟨hh.1, h.2⟩, ⟨hh.2, h2⟩⟩⟩
    rw [this]
    exact ((isOpen_congruenceSubgroup k n m).preimage continuous_subtype_val).inter
      ((isOpen_congruenceSubgroup k n m).preimage
        ((continuous_const.mul continuous_subtype_val).mul continuous_const))
  · intro a ha b hb
    refine ⟨K.mul_mem (K.mul_mem ha hb.1) (K.inv_mem ha), ?_⟩
    have hb2 : g⁻¹ * b * g ∈ K := (memK' K g b).1 hb.2
    refine (memK' K g _).2 ?_
    have e : g⁻¹ * (a * b * a⁻¹) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) * (g⁻¹ * a * g)⁻¹ := by group
    rw [e]
    obtain ⟨hG, -, hint⟩ := hKint a ha
    have hw : g⁻¹ * a * g ∈ GzS Z := (GzS Z).mul_mem ((GzS Z).mul_mem hginv hG) hg
    exact ⟨conj_mem_congruenceSubgroup k n hint hb2.1,
      (GzS Z).mul_mem ((GzS Z).mul_mem hw hb2.2) ((GzS Z).inv_mem hw)⟩
  · intro a ha b hb
    refine ⟨?_, K'.mul_mem (K'.mul_mem ha hb.2) (K'.inv_mem ha)⟩
    obtain ⟨hG, hint, -⟩ := hK'int a ha
    exact ⟨conj_mem_congruenceSubgroup k n hint hb.1.1,
      (GzS Z).mul_mem ((GzS Z).mul_mem hG hb.1.2) ((GzS Z).inv_mem hG)⟩
  · unfold modul
    rw [e1, e2, e3, e4]
    set N : ℝ := (distribHaarChar k (LinearEquiv.det (LinearEquiv.ofInjectiveEndo _ (adL_restrict_inj g _ hSinv))) : ℝ)
      with hNdef
    have hN : 0 < N := NNReal.coe_pos.2 distribHaarChar_pos
    have ha : ((I ⊓ I').relIndex I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 nC1
    have hb : ((Is ⊓ I's).relIndex Is : ℝ) ≠ 0 := Nat.cast_ne_zero.2 nS1
    have hb' : ((Is ⊓ I's).relIndex I's : ℝ) ≠ 0 := Nat.cast_ne_zero.2 nS2
    have ea : ((I ⊓ I').relIndex I' : ℝ) = (I ⊓ I').relIndex I := (div_eq_one_iff_eq ha).1 rC
    have eb : ((Is ⊓ I's).relIndex I's : ℝ) = N * (Is ⊓ I's).relIndex Is := (div_eq_iff hb).1 rS
    show _ = (N)⁻¹
    rw [ea, eb]
    field_simp
end PositivityTheory.RgUd.TP.Nil.Orb.Mod
