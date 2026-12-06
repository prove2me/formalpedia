-- Prove2me | solution 1 for GlobalTheory.StdLatInner.exists_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:50.363496+00:00
-- url     : https://prove2.me/submissions/d2c0be09-2bce-461a-b396-b50a0d322900

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_2e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInnerLatticeImageFrameQuotient
import Theorems.hex_d9.hex_f3.Thm_GlobalTheory_StdLatInner_h_sum_left
import Theorems.hex_dc.hex_bd.Thm_GlobalTheory_StdLatInner_h_sum_right
import Theorems.hex_6d.hex_b7.Thm_GlobalTheory_StdLatInner_h_smul_right
import Theorems.hex_e7.hex_1c.Thm_GlobalTheory_StdLatInner_h_sub_left
import Theorems.hex_18.hex_0f.Thm_GlobalTheory_StdLatInner_h_sub_right
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_StdLatInner_h_add_right
import Theorems.hex_5b.hex_c8.Thm_GlobalTheory_StdLatInner_mem_perp_X
import Theorems.hex_41.hex_7f.Thm_GlobalTheory_StdLatInner_mkW_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_27.Thm_GlobalTheory_UnramOrder_order_facts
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StdLatInner
namespace GlobalTheory.StdLatInner
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → H.IsFrame Λ r Fr.f Fr.T → ∀ y : Fin r → V, (∀ a, y a ∈ Λ) → (∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0) → ∃ L : Submodule M.L.O (H.Wb Fr.f), (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f ∧ Fr.IsInner L := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r Fr Λ hSD hFr yv hyΛ hy
  letI := hM.loc
  haveI := hM.char0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  haveI hPIR : IsPrincipalIdealRing M.L.O := (GlobalTheory.UnramOrder.order_facts M.L ϖ hϖ).2.2.2.1
  have hXiso : H.X Fr.f ≤ H.perp (H.X Fr.f) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact (mem_perp_X H Fr.f _).2 fun b =>
      Fr.h_iso _ _ (Or.inl (Fin.castSucc_ne_last a))
  have hXperp : ∀ ξ ∈ H.X Fr.f, ∀ v ∈ H.perp (H.X Fr.f), H.h ξ v = 0 := by
    intro ξ hξ v hv
    rw [H.h_herm v ξ, hv ξ hξ, map_zero]
  have heX : ∀ a : Fin r, Fr.f a.castSucc ∈ H.X Fr.f := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hsX : ∀ c : Fin r → E, ∑ j, c j • Fr.f j.castSucc ∈ H.X Fr.f := fun c =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (heX j)
  have hyf : ∀ j b : Fin r, H.h (yv j) (Fr.f b.castSucc) = if b = j then 1 else 0 := by
    intro j b
    rw [hy j b.castSucc]
    simp [Fin.castSucc_inj]
  have hO : ∀ u ∈ Λ, ∀ v ∈ Λ, H.h u v ∈ M.L.O := fun u hu v hv => (hSD.2.2 u).1 hu v hv
  have hsmulΛ : ∀ (a : E), a ∈ M.L.O → ∀ v ∈ Λ, a • v ∈ Λ := by
    intro a ha v hv
    have := Λ.smul_mem (⟨a, ha⟩ : M.L.O) hv
    exact this
  let P : Submodule M.L.O ↥(H.perp (H.X Fr.f)) :=
    Λ.comap ((H.perp (H.X Fr.f)).subtype.restrictScalars M.L.O)
  let g := (H.mkW Fr.f).restrictScalars M.L.O
  have hmemL : ∀ w : ↥(H.perp (H.X Fr.f)), H.mkW Fr.f w ∈ P.map g ↔
      ∃ x : ↥(H.perp (H.X Fr.f)), (x : V) ∈ Λ ∧ (w : V) - x ∈ H.X Fr.f := by
    intro w
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      have := (mkW_eq H Fr.f x w).1 he
      have := Submodule.neg_mem _ this
      rwa [neg_sub] at this
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      show H.mkW Fr.f x = H.mkW Fr.f w
      refine (mkW_eq H Fr.f x w).2 ?_
      have := Submodule.neg_mem _ he
      rwa [neg_sub] at this
  refine ⟨P.map g, ?_, ?_, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  · refine Submodule.FG.map _ ?_
    refine Submodule.fg_of_fg_map_injective ((H.perp (H.X Fr.f)).subtype.restrictScalars M.L.O)
      Subtype.val_injective ?_
    exact Submodule.FG.of_le hSD.1 (Submodule.map_comap_le _ _)
  · intro x
    constructor
    · intro hx w hw
      obtain ⟨x', hx'Λ, hxx'⟩ := (hmemL x).1 hx
      obtain ⟨w', hw'Λ, hww'⟩ := (hmemL w).1 hw
      have hsplit : H.h x w = H.h x' w' + H.h x' ((w : V) - w') + H.h ((x : V) - x') w'
          + H.h ((x : V) - x') ((w : V) - w') := by
        simp only [h_sub_left, h_sub_right]; ring
      rw [hsplit, x'.2 _ hww', hXperp _ hxx' _ w'.2, hXperp _ hxx' _ (hXiso hww')]
      simpa using hO _ hx'Λ _ hw'Λ
    · intro hx
      set c : Fin r → E := fun j => H.h x (yv j) with hc
      set x₁ : V := (x : V) - ∑ j, c j • Fr.f j.castSucc with hx₁
      have hx₁p : x₁ ∈ H.perp (H.X Fr.f) := Submodule.sub_mem _ x.2 (hXiso (hsX c))
      have hx₁y : ∀ j, H.h x₁ (yv j) = 0 := by
        intro j
        rw [hx₁, h_sub_left, h_sum_left]
        have : ∀ i ∈ Finset.univ, H.h (c i • Fr.f i.castSucc) (yv j) = if i = j then c i else 0 := by
          intro i _
          rw [H.h_smul_left, H.h_herm (yv j), hyf j i]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' Finset.univ j c]
        simp [hc]
      have hx₁Λ : x₁ ∈ Λ := by
        refine (hSD.2.2 x₁).2 fun u hu => ?_
        set a : Fin r → E := fun j => H.h u (Fr.f j.castSucc) with ha
        set u' : V := u - ∑ j, a j • yv j with hu'
        have hu'Λ : u' ∈ Λ := Λ.sub_mem hu (Λ.sum_mem fun j _ =>
          hsmulΛ _ (hO _ hu _ (hFr.1.1 _)) _ (hyΛ j))
        have hu'p : u' ∈ H.perp (H.X Fr.f) := by
          refine (mem_perp_X H Fr.f u').2 fun b => ?_
          rw [hu', h_sub_left, h_sum_left]
          have : ∀ j ∈ Finset.univ, H.h (a j • yv j) (Fr.f b.castSucc) = if b = j then a j else 0 := by
            intro j _
            rw [H.h_smul_left, hyf j b]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq Finset.univ b a]
          simp [ha]
        have hu_eq : u = u' + ∑ j, a j • yv j := by rw [hu']; abel
        have h1 : H.h x₁ u = H.h x₁ u' := by
          rw [hu_eq, h_add_right, h_sum_right]
          simp [h_smul_right, hx₁y]
        have h2 : H.h x₁ u' = H.h x u' := by
          rw [hx₁, h_sub_left, hXperp _ (hsX c) _ hu'p, sub_zero]
        rw [h1, h2]
        refine hx ⟨u', hu'p⟩ ((hmemL _).2 ⟨⟨u', hu'p⟩, hu'Λ, by simp⟩)
      refine (hmemL x).2 ⟨⟨x₁, hx₁p⟩, hx₁Λ, ?_⟩
      show (x : V) - x₁ ∈ H.X Fr.f
      rw [hx₁, sub_sub_cancel]
      exact hsX c
  · have hzp : Fr.z ∈ H.perp (H.X Fr.f) :=
      (mem_perp_X H Fr.f _).2 fun a => Fr.h_iso _ _ (Or.inr (Fin.castSucc_ne_last a))
    refine ⟨⟨Fr.z, hzp⟩, rfl, (hmemL _).2 ⟨⟨Fr.z, hzp⟩, hFr.1.1 _, by simp⟩, ?_⟩
    intro c w hw he
    obtain ⟨w', hw'Λ, hww'⟩ := (hmemL w).1 hw
    rw [← map_smul, mkW_eq] at he
    have hξ : Fr.z - (c : E) • (w' : V) ∈ H.X Fr.f := by
      have h3 : (c : E) • ((w : V) - w') ∈ H.X Fr.f := Submodule.smul_mem _ _ hww'
      have := Submodule.add_mem _ he h3
      rw [smul_sub] at this
      simpa using this
    have hXz : ∀ ξ ∈ H.X Fr.f, H.h ξ Fr.z = 0 := fun ξ hξ => hXperp ξ hξ _ hzp
    have hzz : H.h Fr.z Fr.z = -(algebraMap F E Fr.T) := Fr.h_zz
    have hcw : (c : E) * H.h w' Fr.z = -(algebraMap F E Fr.T) := by
      have := hXz _ hξ
      rw [h_sub_left, H.h_smul_left, hzz] at this
      linear_combination -this
    have hTu : IsUnit (-(algebraMap F E Fr.T)) :=
      ((IsUnit.mk0 _ hFr.2.2.2.2).map (algebraMap F E)).neg
    have hcu : IsUnit (c : E) := isUnit_of_mul_isUnit_left (hcw ▸ hTu)
    have hspan : (w' : V) ∈ Submodule.span E (Set.range Fr.f) := by
      obtain ⟨u, hu⟩ := hcu
      have hcw' : (c : E) • (w' : V) ∈ Submodule.span E (Set.range Fr.f) := by
        have hz : Fr.z ∈ Submodule.span E (Set.range Fr.f) := Submodule.subset_span ⟨_, rfl⟩
        have hX : H.X Fr.f ≤ Submodule.span E (Set.range Fr.f) :=
          Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)
        have := Submodule.sub_mem _ hz (hX hξ)
        simpa using this
      have := Submodule.smul_mem _ (↑u⁻¹ : E) hcw'
      rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at this
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun M.L.O).1 (hFr.1.2.2 _ hw'Λ hspan)
    have hwz : H.h w' Fr.z = (d (Fin.last r) : E) * -(algebraMap F E Fr.T) := by
      rw [← hd, h_sum_left, Fin.sum_univ_castSucc]
      have : ∀ i : Fin r, H.h (d i.castSucc • Fr.f i.castSucc) Fr.z = 0 := by
        intro i
        rw [Subring.smul_def, H.h_smul_left]
        rw [show Fr.z = Fr.f (Fin.last r) from rfl, Fr.h_iso _ _ (Or.inl (Fin.castSucc_ne_last i)), mul_zero]
      simp only [this, Finset.sum_const_zero, zero_add]
      rw [Subring.smul_def, H.h_smul_left]
      exact congrArg _ Fr.h_zz
    rw [hwz, ← mul_assoc] at hcw
    have hcd : (c : E) * d (Fin.last r) = 1 := by
      exact (hTu.mul_left_inj).1 (by rw [hcw, one_mul])
    exact IsUnit.of_mul_eq_one (d (Fin.last r)) (Subtype.ext (by simpa using hcd))
end GlobalTheory.StdLatInner
