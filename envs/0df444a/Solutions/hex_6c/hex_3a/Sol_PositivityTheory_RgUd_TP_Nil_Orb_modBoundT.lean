-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.modBoundT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:35.514183+00:00
-- url     : https://prove2.me/submissions/dc1cf11b-757d-4459-956a-c66e95168b4f

import Definitions.hex_4d.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceForm
import Definitions.hex_e7.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_DetSqT
import Definitions.hex_34.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_ModulEqT
import Definitions.hex_0c.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_WtI
import Definitions.hex_96.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_NabsPow
import Definitions.hex_5d.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_ModBoundT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_SplitWeil_Model_nabs_mul
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_19.hex_f1.Thm_GlobalTheory_SplitWeil_nabs_mul
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_6c.hex_4c.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_det_sqT
import Theorems.hex_e8.hex_29.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_infinite_local
import Theorems.hex_72.hex_e0.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_modul_eqT
import Theorems.hex_03.hex_a8.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_wtI
import Theorems.hex_aa.hex_12.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_det_split
import Theorems.hex_7c.hex_b2.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_C_iff
import Theorems.hex_bf.hex_a3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_nabs_mul
import Theorems.hex_ef.hex_94.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_nabs_pos
import Theorems.hex_11.hex_e9.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_nabs_pow
import Theorems.hex_57.hex_18.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_ratio
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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


section
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal GlobalTheory.SplitWeil
namespace PositivityTheory.RgUd.TP.Nil.Orb
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound PositivityTheory.RgUd.TP.Nil.Orb.Mod
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem det_restrict_toLin_congr {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) (h : A = B)
    (W : Submodule k (Fin n → k)) (hA : ∀ y ∈ W, Matrix.toLin' A y ∈ W)
    (hB : ∀ y ∈ W, Matrix.toLin' B y ∈ W) :
    LinearMap.det ((Matrix.toLin' A).restrict hA) = LinearMap.det ((Matrix.toLin' B).restrict hB) := by
  subst h
  rfl
end PositivityTheory.RgUd.TP.Nil.Orb
end
end

set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound PositivityTheory.RgUd.TP.Nil.Orb.Mod
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Nil.Orb
theorem _root_.solution (hT : PositivityTheory.RgUd.TP.TraceForm k) : ModBound (k := k) := by
  intro n Z hZ hd c hc p P w hp hnil hv hg hcent
  obtain ⟨τ, h1, h2, -⟩ := hT n Z hZ
  have hτ : PositivityTheory.RgUd.TP.Nil.Orb.Mod.IsTau Z τ := ⟨h1, h2⟩
  have hR : PositivityTheory.RgUd.T.Nil.Orb.BModbound.RatioP k n :=
    fun V γ hγ φ X Y hX hY => PositivityTheory.RgUd.T.Nil.Orb.BModbound.ratio V γ hγ φ X Y hX hY
  haveI : Infinite k := PositivityTheory.RgUd.TP.Nil.Orb.Mod.infinite_local
  have hxB : p.1 - c ∈ Bz Z := by
    intro a ha
    rw [mul_sub, sub_mul, hp a ha, hZ.1 a ha c hc]
  let gt : kˣ → GL (Fin n) k := fun t => P * ⟨diagonal (fun i => ((t ^ w i : kˣ) : k)),
    diagonal (fun i => (((t ^ w i)⁻¹ : kˣ) : k)),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact Units.mul_inv _,
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact Units.inv_mul _⟩ * P⁻¹
  have hval : ∀ t : kˣ, ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      P.val * diagonal (fun i => ((t ^ w i : kˣ) : k)) * P⁻¹.val := fun t => rfl
  have hgZ : ∀ t : kˣ, gt t ∈ Gz Z := by
    intro t a ha
    have h : a * ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) =
        ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * a := (hg t).1 a ha
    exact h
  have hgx : ∀ t : kˣ, ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * (p.1 - c) *
      (((gt t)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = (t : k) • (p.1 - c) := by
    intro t
    have h : ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * (p.1 - c) =
        (t : k) • ((p.1 - c) * ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) := (hg t).2.1
    rw [h, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have hgv : ∀ t : kˣ, ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *ᵥ p.2 = p.2 :=
    fun t => (hg t).2.2
  have hinv : ∀ t : kˣ, ∀ y ∈ cAv Z (p.1 - c) p.2,
      (Matrix.toLin' (P.val * diagonal (fun i => ((t ^ w i : kˣ) : k)) * P⁻¹.val)) y ∈
        cAv Z (p.1 - c) p.2 :=
    fun t => cAv_inv Z (p.1 - c) p.2 (gt t) (hgZ t) (t : k) t.ne_zero (hgx t) (hgv t)
  have hW : ∀ y ∈ cAv Z (p.1 - c) p.2, ∃ u : Fin n → k, y = P.val *ᵥ u ∧ ∀ i, w i < 0 → u i = 0 := by
    rintro y ⟨a, ⟨haB, hax⟩, rfl⟩
    have hap : a * p.1 = p.1 * a := by
      have hca : c * a = a * c := haB c hc
      have h3 := hax
      rw [mul_sub, sub_mul, hca] at h3
      exact sub_left_inj.mp h3
    obtain ⟨u, hu1, hu2⟩ := hcent a (fun z hz => haB z hz) hap
    exact ⟨u, hu1, hu2⟩
  obtain ⟨m, hm⟩ := PositivityTheory.RgUd.TP.Nil.Orb.Mod.wtI P w (cAv Z (p.1 - c) p.2) hinv hW
  have hZle : Subalgebra.toSubmodule Z ≤ cA Z (p.1 - c) := by
    intro a ha
    exact ⟨fun z hz => hZ.1 z hz a ha, hxB a ha⟩
  have hcAle : cA Z (p.1 - c) ≤
      Subalgebra.toSubmodule (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) := by
    intro a ha
    exact (PositivityTheory.RgUd.T.Nil.Orb.BModbound.mem_C_iff Z a).2 ha.1
  have hdB : dB0 Z = finrank k (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) -
      finrank k Z := rfl
  have hlt : finrank k Z < finrank k (cA Z (p.1 - c)) := by
    rw [← Subalgebra.finrank_toSubmodule]
    rcases (Submodule.finrank_mono hZle).lt_or_eq with h | h
    · exact h
    · exfalso
      have heq := Submodule.eq_of_le_of_finrank_eq hZle h
      have hxZ : p.1 - c ∈ Z := by
        have h4 : p.1 - c ∈ cA Z (p.1 - c) := ⟨hxB, rfl⟩
        rw [← heq] at h4
        exact h4
      have hx0 : p.1 - c = 0 := by
        have hn : IsNilpotent (⟨p.1 - c, hxZ⟩ : Z) := by
          obtain ⟨j, hj⟩ := hnil
          exact ⟨j, Subtype.ext (by simpa using hj)⟩
        haveI := hZ.2
        have h5 := hn.eq_zero
        simpa using congrArg Subtype.val h5
      have hCle : Subalgebra.toSubmodule
          (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) ≤ cA Z (p.1 - c) := by
        intro a ha
        refine ⟨(PositivityTheory.RgUd.T.Nil.Orb.BModbound.mem_C_iff Z a).1 ha, ?_⟩
        rw [hx0, mul_zero, zero_mul]
      have h6 := Submodule.finrank_mono hCle
      rw [← heq, Subalgebra.finrank_toSubmodule, Subalgebra.finrank_toSubmodule] at h6
      omega
  have h7 := Submodule.finrank_mono hcAle
  rw [Subalgebra.finrank_toSubmodule] at h7
  set D := finrank k (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) -
    finrank k (cA Z (p.1 - c)) with hD
  have hDlt : D < dB0 Z := by omega
  refine ⟨(D : ℝ) / 2 - m, ?_, ?_⟩
  · have h8 : (D : ℝ) < (dB0 Z : ℝ) := by exact_mod_cast hDlt
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · intro t _
    obtain ⟨K, L, u, hu, hK1, hK2, hK3, hL1, hL2, hL3, hL4, hmod⟩ :=
      PositivityTheory.RgUd.TP.Nil.Orb.Mod.modul_eqT hR Z hZ τ hτ c hc p hp (gt t) (hgZ t) (t : k) t.ne_zero
        (hgx t) (hgv t)
    refine ⟨K, L, gt t, hK1, hK2, hK3, hL1, hL2, hL3, hL4, hval t, ?_⟩
    rw [hmod]
    have hs := det_split Z (p.1 - c) p.2 (gt t) (hgZ t) (t : k) t.ne_zero (hgx t) (hgv t)
    have hq := PositivityTheory.RgUd.TP.Nil.Orb.Mod.det_sqT Z τ hτ (p.1 - c) hxB (gt t) (hgZ t) (t : k)
      t.ne_zero (hgx t)
    have hw : LinearMap.det ((Matrix.toLin' ((gt t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)).restrict
        (cAv_inv Z (p.1 - c) p.2 (gt t) (hgZ t) (t : k) t.ne_zero (hgx t) (hgv t))) = (t : k) ^ m := by
      rw [← hm t]
      exact det_restrict_toLin_congr k _ _ (hval t) _ _ _
    rw [hw, ← hu] at hs
    rw [hs] at hq
    have hU : (u * t ^ m) ^ 2 = t ^ D := Units.ext (by push_cast; exact hq)
    have hN := congrArg (nabs k) hU
    rw [PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_pow, PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_mul,
      PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_pow, PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_pow] at hN
    have hv0 := PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_pos u
    have hs0 := PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_pos t
    have hlog := congrArg Real.log hN
    rw [Real.log_pow, Real.log_mul hv0.ne' (pow_pos hs0 m).ne', Real.log_pow, Real.log_pow] at hlog
    rw [Real.rpow_def_of_pos (inv_pos.2 hs0), Real.log_inv]
    rw [← Real.exp_log (inv_pos.2 hv0), Real.log_inv]
    congr 1
    push_cast at hlog
    linear_combination (-1 / 2) * hlog
end PositivityTheory.RgUd.TP.Nil.Orb
