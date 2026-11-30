-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.Mod.det_sqT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:16.836447+00:00
-- url     : https://prove2.me/submissions/54114a02-e04a-4109-95b0-2991a43e58af

import Definitions.hex_7f.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_HaarEqOneOfSq
import Definitions.hex_a5.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetSurj
import Definitions.hex_e7.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_DetSqT
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_ac.hex_6e.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_det_C_sq
import Theorems.hex_dd.hex_95.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_det_surj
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Matrix Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Mod
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil.Orb.BModbound
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Orb.Mod
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (hτ : IsTau Z τ) (x : Matrix (Fin n) (Fin n) k)
    (hx : x ∈ Bz Z) (g : GL (Fin n) k) (hg : g ∈ Gz Z) (t : k) (ht : t ≠ 0) (hgx : g.val * x * g⁻¹.val = t • x) :
    (LinearMap.det ((adL g).restrict (cA_inv Z x g hg t ht hgx))) ^ 2 =
      t ^ (finrank k (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) - finrank k (cA Z x)) := by
  classical
  set Cs : Submodule k (Matrix (Fin n) (Fin n) k) :=
    (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))).toSubmodule with hCs
  have memC : ∀ y : Matrix (Fin n) (Fin n) k, y ∈ Cs ↔ y ∈ Bz Z := by
    intro y
    show y ∈ Subalgebra.centralizer k _ ↔ _
    rw [Subalgebra.mem_centralizer_iff]
    rfl
  have hxC : x ∈ Cs := (memC x).2 hx

  have hgx1 : g.val * x = t • (x * g.val) := by
    have := congrArg (· * g.val) hgx
    simpa [mul_assoc, smul_mul_assoc] using this
  have hxg : x * g.val = t⁻¹ • (g.val * x) := by
    rw [hgx1, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hgx2 : x * g⁻¹.val = t • (g⁻¹.val * x) := by
    have := congrArg (g⁻¹.val * ·) hgx
    simpa [← mul_assoc, mul_smul_comm] using this
  have hginx : g⁻¹.val * x = t⁻¹ • (x * g⁻¹.val) := by
    rw [hgx2, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hginv : g⁻¹ ∈ Gz Z := fun a ha => PositivityTheory.RgUd.T.Desc.UniPf.inv_comm_of_comm g a (hg a ha)
  have hgx' : (g⁻¹).val * x * (g⁻¹)⁻¹.val = t⁻¹ • x := by
    rw [inv_inv, hginx, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

  set ψ : Module.End k Cs := (adL g).restrict (cC_inv Z g hg) with hψdef
  have hψ : ∀ y : Cs, ((ψ y : Cs) : Matrix (Fin n) (Fin n) k) = g.val * y * g⁻¹.val := fun y => adL_apply g y
  have hδmem : ∀ y ∈ Cs, (LinearMap.mulLeft k x - LinearMap.mulRight k x) y ∈ Cs := by
    intro y hy
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    exact Cs.sub_mem (Subalgebra.mul_mem _ hxC hy) (Subalgebra.mul_mem _ hy hxC)
  set δ : Module.End k Cs := (LinearMap.mulLeft k x - LinearMap.mulRight k x).restrict hδmem with hδdef
  have hδ : ∀ y : Cs, ((δ y : Cs) : Matrix (Fin n) (Fin n) k) = x * y - y * x := fun y => rfl

  set A' : Submodule k Cs := (cA Z x).comap Cs.subtype with hA'def
  have hAC : cA Z x ≤ Cs := fun y hy => (memC y).2 hy.1
  have hkerδ : LinearMap.ker δ = A' := by
    ext y
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      have h' : x * (y : Matrix (Fin n) (Fin n) k) - y * x = 0 := by rw [← hδ, h]; rfl
      exact ⟨(memC y).1 y.2, (sub_eq_zero.1 h').symm⟩
    · intro h
      have h2 : (y : Matrix (Fin n) (Fin n) k) * x = x * y := h.2
      apply Subtype.ext
      rw [hδ, ← h2, sub_self]; rfl
  have hA' : ∀ y ∈ A', ψ y ∈ A' := by
    intro y hy
    show ((ψ y : Cs) : Matrix (Fin n) (Fin n) k) ∈ cA Z x
    exact cA_inv Z x g hg t ht hgx _ hy
  set ψinv : Module.End k Cs := (adL g⁻¹).restrict (cC_inv Z g⁻¹ hginv) with hψinvdef
  have hψinv : ∀ y : Cs, ((ψinv y : Cs) : Matrix (Fin n) (Fin n) k) = g⁻¹.val * y * g.val := by
    intro y
    show adL g⁻¹ y = _
    rw [adL_apply, inv_inv]
  have hA'inv : ∀ y ∈ A', ψinv y ∈ A' := by
    intro y hy
    show ((ψinv y : Cs) : Matrix (Fin n) (Fin n) k) ∈ cA Z x
    exact cA_inv Z x g⁻¹ hginv t⁻¹ (inv_ne_zero ht) hgx' _ hy
  set ρ : Module.End k A' := ψ.restrict hA' with hρdef
  set ρinv : Module.End k A' := ψinv.restrict hA'inv with hρinvdef

  have hB : ∀ y ∈ LinearMap.range δ, ψ y ∈ LinearMap.range δ := by
    rintro _ ⟨z, rfl⟩
    refine ⟨t • ψ z, ?_⟩
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, hδ, hψ, hψ, hδ]
    calc t • (x * (g.val * z * g⁻¹.val) - g.val * z * g⁻¹.val * x)
        = t • ((x * g.val) * z * g⁻¹.val - g.val * z * (g⁻¹.val * x)) := by simp only [mul_assoc]
      _ = g.val * (x * z - z * x) * g⁻¹.val := by
          rw [hxg, hginx, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul,
            mul_inv_cancel₀ ht, one_smul]
          simp only [mul_sub, sub_mul, mul_assoc]

  have E1 : LinearMap.det ψ = LinearMap.det ρ * LinearMap.det (t⁻¹ • ψ.restrict hB) := by
    refine det_surj ψ (t⁻¹ • ψ.restrict hB) δ.rangeRestrict δ.surjective_rangeRestrict ?_ A' ?_ hA'
    · intro y
      apply Subtype.ext
      apply Subtype.ext
      show x * ((ψ y : Cs) : Matrix (Fin n) (Fin n) k) - ((ψ y : Cs) : Matrix (Fin n) (Fin n) k) * x =
        t⁻¹ • ((ψ (δ y) : Cs) : Matrix (Fin n) (Fin n) k)
      rw [hψ, hψ, hδ]
      calc x * (g.val * y * g⁻¹.val) - g.val * y * g⁻¹.val * x
          = (x * g.val) * y * g⁻¹.val - g.val * y * (g⁻¹.val * x) := by simp only [mul_assoc]
        _ = t⁻¹ • (g.val * (x * y - y * x) * g⁻¹.val) := by
          rw [hxg, hginx, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub]
          simp only [mul_sub, sub_mul, mul_assoc]
    · rw [LinearMap.ker_rangeRestrict, hkerδ]

  let Φ : Cs →ₗ[k] Module.Dual k Cs := LinearMap.mk₂ k
    (fun y z : Cs => τ ((y : Matrix (Fin n) (Fin n) k) * (z : Matrix (Fin n) (Fin n) k)))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)
  have hΦ : ∀ y z : Cs, Φ y z = τ ((y : Matrix (Fin n) (Fin n) k) * (z : Matrix (Fin n) (Fin n) k)) :=
    fun _ _ => rfl
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.ext
    refine hτ.2 y ((memC y).1 y.2) (fun z hz => ?_)
    have := LinearMap.congr_fun hy ⟨z, (memC z).2 hz⟩
    rw [hΦ] at this
    exact this
  have hΦsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hΦinj
  let L2 : Cs →ₗ[k] Module.Dual k A' := A'.subtype.dualMap ∘ₗ Φ
  have hL2 : ∀ (y : Cs) (a : A'), L2 y a = τ ((y : Matrix (Fin n) (Fin n) k) * ((a : Cs) : Matrix (Fin n) (Fin n) k)) :=
    fun _ _ => rfl
  have hL2surj : Function.Surjective L2 :=
    (LinearMap.dualMap_surjective_of_injective A'.injective_subtype).comp hΦsurj
  have hrk : finrank k (LinearMap.range δ) + finrank k A' = finrank k Cs := by
    rw [← hkerδ]; exact LinearMap.finrank_range_add_finrank_ker δ
  have hBker : LinearMap.range δ = LinearMap.ker L2 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      ext a
      rw [hL2, hδ, LinearMap.zero_apply]
      have ha : ((a : Cs) : Matrix (Fin n) (Fin n) k) * x = x * ((a : Cs) : Matrix (Fin n) (Fin n) k) := a.2.2
      have hza : (z : Matrix (Fin n) (Fin n) k) * ((a : Cs) : Matrix (Fin n) (Fin n) k) ∈ Cs :=
        Subalgebra.mul_mem _ z.2 (a : Cs).2
      have hs := hτ.1 x hx _ ((memC _).1 hza)
      rw [sub_mul, map_sub, mul_assoc, hs, mul_assoc, ha, ← mul_assoc, sub_self]
    · have h2 := LinearMap.finrank_range_add_finrank_ker L2
      rw [LinearMap.range_eq_top.2 hL2surj, finrank_top, Subspace.dual_finrank_eq] at h2
      omega
  have E2 : LinearMap.det ψ = LinearMap.det (ψ.restrict hB) * LinearMap.det ρinv.dualMap := by
    refine det_surj ψ ρinv.dualMap L2 hL2surj ?_ (LinearMap.range δ) hBker hB
    intro y
    ext a
    rw [hL2, LinearMap.dualMap_apply, hL2, hψ]
    show τ (g.val * (y : Matrix (Fin n) (Fin n) k) * g⁻¹.val * ((a : Cs) : Matrix (Fin n) (Fin n) k)) =
      τ ((y : Matrix (Fin n) (Fin n) k) * ((ψinv a : Cs) : Matrix (Fin n) (Fin n) k))
    rw [hψinv]
    have hgC : g.val ∈ Cs := (memC _).2 fun a ha => hg a ha
    have hginvC : g⁻¹.val ∈ Cs := (memC _).2 fun a ha => hginv a ha
    have hm : (y : Matrix (Fin n) (Fin n) k) * g⁻¹.val * ((a : Cs) : Matrix (Fin n) (Fin n) k) ∈ Cs :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ y.2 hginvC) (a : Cs).2
    have h1 := hτ.1 g.val ((memC _).1 hgC) _ ((memC _).1 hm)
    calc τ (g.val * (y : Matrix (Fin n) (Fin n) k) * g⁻¹.val * ((a : Cs) : Matrix (Fin n) (Fin n) k))
        = τ (g.val * ((y : Matrix (Fin n) (Fin n) k) * g⁻¹.val * ((a : Cs) : Matrix (Fin n) (Fin n) k))) := by
          simp only [mul_assoc]
      _ = τ ((y : Matrix (Fin n) (Fin n) k) * g⁻¹.val * ((a : Cs) : Matrix (Fin n) (Fin n) k) * g.val) := h1
      _ = τ ((y : Matrix (Fin n) (Fin n) k) * (g⁻¹.val * ((a : Cs) : Matrix (Fin n) (Fin n) k) * g.val)) := by
          simp only [mul_assoc]
  have E3 : LinearMap.det ρinv * LinearMap.det ρ = 1 := by
    rw [← LinearMap.det_comp]
    have : ρinv ∘ₗ ρ = LinearMap.id := by
      apply LinearMap.ext; intro y
      apply Subtype.ext; apply Subtype.ext
      show ((ψinv (ψ y) : Cs) : Matrix (Fin n) (Fin n) k) = ((y : Cs) : Matrix (Fin n) (Fin n) k)
      rw [hψinv, hψ]
      simp [mul_assoc]
    rw [this, LinearMap.det_id]
  have E0 : LinearMap.det ψ ^ 2 = 1 := det_C_sq Z τ hτ g hg
  have hψ0 : LinearMap.det ψ ≠ 0 := fun h => by rw [h] at E0; simp at E0

  let eA : A' ≃ₗ[k] cA Z x := Submodule.comapSubtypeEquivOfLe hAC
  have hρA : (eA : A' →ₗ[k] cA Z x) ∘ₗ ρ ∘ₗ (eA.symm : cA Z x →ₗ[k] A') =
      (adL g).restrict (cA_inv Z x g hg t ht hgx) := by
    apply LinearMap.ext; intro y
    apply Subtype.ext
    show ((ψ (eA.symm y : A') : Cs) : Matrix (Fin n) (Fin n) k) = adL g y
    rw [hψ, adL_apply]
    rfl
  have hdetA : LinearMap.det ((adL g).restrict (cA_inv Z x g hg t ht hgx)) = LinearMap.det ρ := by
    rw [← hρA, LinearMap.det_conj]
  have hfr : finrank k (cA Z x) = finrank k A' := eA.finrank_eq.symm
  have hfrC : finrank k (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) = finrank k Cs := rfl
  rw [hdetA, hfr, hfrC, show finrank k Cs - finrank k A' = finrank k (LinearMap.range δ) by omega]
  set r := finrank k (LinearMap.range δ)
  rw [LinearMap.det_dualMap] at E2
  have hdB : LinearMap.det (ψ.restrict hB) = LinearMap.det ψ * LinearMap.det ρ := by
    rw [E2, mul_assoc, E3, mul_one]
  rw [LinearMap.det_smul, hdB] at E1
  have key : LinearMap.det ψ * t ^ r = LinearMap.det ψ * LinearMap.det ρ ^ 2 := by
    calc LinearMap.det ψ * t ^ r
        = LinearMap.det ρ * (t⁻¹ ^ finrank k (LinearMap.range δ) * (LinearMap.det ψ * LinearMap.det ρ)) * t ^ r := by
          rw [← E1]
      _ = LinearMap.det ψ * LinearMap.det ρ ^ 2 * (t⁻¹ ^ r * t ^ r) := by ring
      _ = LinearMap.det ψ * LinearMap.det ρ ^ 2 := by rw [← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one]
  exact (mul_left_cancel₀ hψ0 key).symm
end PositivityTheory.RgUd.TP.Nil.Orb.Mod
