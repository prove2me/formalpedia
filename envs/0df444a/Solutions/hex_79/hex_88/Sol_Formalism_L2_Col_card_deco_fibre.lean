-- Prove2me | solution 1 for Formalism.L2.Col.card_deco_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:32.424752+00:00
-- url     : https://prove2.me/submissions/97721023-31ee-4cb8-9900-fbbf7f619438

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_29.hex_b4.Thm_Formalism_L2_Col_exists_frameAt
import Theorems.hex_a0.hex_3d.Thm_Formalism_L2_Col_FrameAt_expand
import Theorems.hex_42.hex_c1.Thm_Formalism_L2_Col_Deco_ofFrames_ok
import Theorems.hex_12.hex_18.Thm_Formalism_L2_Col_card_subtype_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (N : Submodule (𝓞 E) (Sp E n)) (hlat : Submodule.IsLattice E N)
    (huni : IsUnimodular (hStd E n) N) :
    Nat.card {d : DecoSet E n ST SG // d.1.N = N} =
      (∏ P : ST, (Nat.card (𝓞 E ⧸ P.1.asIdeal) ^ n - 1)) * ∏ w : SG, Nat.card (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)) := by
  classical
  choose β hβ using fun P : HeightOneSpectrum (𝓞 E) =>
    exists_frameAt P N hlat.fg hlat.span_eq_top (n := n) (by simp)
  choose y hyN hyβ using fun (P : HeightOneSpectrum (𝓞 E)) (i : Fin n) => (hβ P).surj (Pi.single i 1)
  let Ψ : (∀ P : ST, {φ : Fin n → 𝓞 E ⧸ P.1.asIdeal // φ ≠ 0}) × GLG E n SG → {d : DecoSet E n ST SG // d.1.N = N} :=
    fun p => ⟨⟨Deco.ofFrames N β (fun P => (p.1 P).1) p.2, Deco.ofFrames_ok hlat huni hβ (fun P => (p.1 P).2) p.2⟩, rfl⟩
  have hinj : Function.Injective Ψ := by
    intro p q hpq
    have h0 : Deco.ofFrames N β (fun P => (p.1 P).1) p.2 = Deco.ofFrames N β (fun P => (q.1 P).1) q.2 :=
      congrArg (fun d : {d : DecoSet E n ST SG // d.1.N = N} => d.1.1) hpq
    refine Prod.ext ?_ ?_
    · funext P
      apply Subtype.ext
      apply dotProduct_eq
      intro c
      obtain ⟨x, -, hx⟩ := (hβ P.1).surj c
      have h1 : (p.1 P).1 ⬝ᵥ β P.1 x = (q.1 P).1 ⬝ᵥ β P.1 x := congrFun (congrFun (congrArg Deco.f h0) P) x
      rwa [hx] at h1
    · funext w
      apply Units.ext
      apply Matrix.mulVec_injective
      funext c
      obtain ⟨x, -, hx⟩ := (hβ w.1).surj c
      have h1 : (p.2 w).1.mulVec (β w.1 x) = (q.2 w).1.mulVec (β w.1 x) :=
        congrFun (congrFun (congrArg Deco.be h0) w) x
      rwa [hx] at h1
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨d, hd⟩
    have hle : ∀ (P : HeightOneSpectrum (𝓞 E)), ∀ x ∈ N, x ∈ d.1.at P := by
      intro P x hx
      exact le_locP P d.1.N (hd ▸ hx)
    have hf : ∀ P : ST, LinOn P.1 N (d.1.f P) := fun P =>
      ⟨fun x hx y hy => d.2.f_add P x (hle _ x hx) y (hle _ y hy), fun a x hx => d.2.f_smul P a x (hle _ x hx)⟩
    have hb : ∀ w : SG, LinOn w.1 N (d.1.be w) := fun w =>
      ⟨fun x hx y hy => d.2.be_add w x (hle _ x hx) y (hle _ y hy), fun a x hx => d.2.be_smul w a x (hle _ x hx)⟩
    have hfx : ∀ (P : ST), ∀ x ∈ N, d.1.f P x = (fun i => d.1.f P (y P.1 i)) ⬝ᵥ β P.1 x := by
      intro P x hx
      rw [(hβ P.1).expand (hf P) (y P.1) (hyN P.1) (hyβ P.1) hx]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hbx : ∀ (w : SG), ∀ x ∈ N,
        d.1.be w x = (Matrix.of fun a i => d.1.be w (y w.1 i) a).mulVec (β w.1 x) := by
      intro w x hx
      rw [(hβ w.1).expand (hb w) (y w.1) (hyN w.1) (hyβ w.1) hx]
      funext a
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hφ : ∀ P : ST, (fun i => d.1.f P (y P.1 i)) ≠ 0 := by
      intro P h0
      obtain ⟨x, hx, hne⟩ := d.2.f_ne P
      apply hne
      rw [hfx P x (hd ▸ hx), h0, zero_dotProduct]
    have hu : ∀ w : SG, IsUnit (Matrix.of fun a i => d.1.be w (y w.1 i) a) := by
      intro w
      rw [← Matrix.mulVec_surjective_iff_isUnit]
      intro c
      obtain ⟨x, hx, hxc⟩ := d.2.be_surj w c
      exact ⟨β w.1 x, by rw [← hbx w x (hd ▸ hx), hxc]⟩
    refine ⟨(fun P => ⟨_, hφ P⟩, fun w => (hu w).unit), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    refine Deco.Ok.ext_on (Deco.ofFrames_ok hlat huni hβ hφ _) d.2 hd.symm ?_ ?_
    · intro P x hx
      exact (hfx P x hx).symm
    · intro w x hx
      exact (hbx w x hx).symm
  rw [← Nat.card_congr (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩), Nat.card_prod, Nat.card_pi, Nat.card_pi]
  congr 1
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [card_subtype_ne, Nat.card_fun, Nat.card_fin]
end Formalism.L2.Col
