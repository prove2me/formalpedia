-- Prove2me | solution 1 for GlobalTheory.TwistChar.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:09:49.968066+00:00
-- url     : https://prove2.me/submissions/f9729f30-6868-436e-9ac6-095a5c2d302c

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Theorems.hex_b8.hex_e2.Thm_GlobalTheory_TwistChar_exists_mul_of_coprime
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistChar
namespace GlobalTheory.TwistChar
theorem _root_.solution {O S : Type} [CommRing O] [CommRing S] (ι : O →+* S) (bar : O →+* O) (c : S →+* S)
    (hbar : ∀ a, bar (bar a) = a) (hcc : ∀ z, c (c z) = z) (hc : ∀ a, c (ι a) = ι (bar a))
    (M p : ℕ) (hMp : p.Coprime M) (I : Ideal O) (hI : I * I.map bar = Ideal.span {(p : O)})
    (hII : I ⊔ I.map bar = ⊤)
    (hlift : ∀ b b' k : S, b * b' = 1 + ((M * p : ℕ) : S) * k → ∃ y : Sˣ, ∃ w, (y : S) = b + ((M * p : ℕ) : S) * w)
    (hdense : ∀ z : S, ∃ a w, z = ι a + p * w)
    (hcon : ∀ (a : O) (w : S), ι a = p * w → ∃ a', a = p * a') :
    ∃ π : S →+* O ⧸ I, (∀ z a, z - ι a ∈ I.map ι → π z = Ideal.Quotient.mk I a) ∧
      (∀ u : (O ⧸ I)ˣ, ∃ x : Sˣ, (x : S) * c x = 1 ∧ (∃ w, (x : S) - 1 = M * w) ∧ π x = u) ∧
      ∀ x : S, x * c x = 1 → (∃ w, x - 1 = M * w) → π x = 1 → ∃ w, x - 1 = ((M * p : ℕ) : S) * w := by
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hII)
  have hpII : (p : O) ∈ I * I.map bar := by rw [hI]; exact Ideal.mem_span_singleton_self _
  have hpI : (p : O) ∈ I := (Ideal.mul_le_inf (I := I) (J := I.map bar) hpII).1
  have hpS : (p : S) ∈ I.map ι := by simpa using Ideal.mem_map_of_mem ι hpI
  have hbj : bar j ∈ I := by
    have : I.map bar ≤ I.comap bar := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simpa [Ideal.mem_comap, hbar] using ha
    exact this hj
  have hmul : ∀ y ∈ I.map ι, ∀ z ∈ (I.map bar).map ι, ∃ w, y * z = p * w := by
    intro y hy z hz
    have := Ideal.mul_mem_mul hy hz
    rw [← Ideal.map_mul, hI, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at this
    exact this
  have hcomap : (I.map ι).comap ι ≤ I := by
    intro a ha
    obtain ⟨w, hw⟩ := hmul _ ha _ (Ideal.mem_map_of_mem ι hj)
    rw [← map_mul] at hw
    obtain ⟨a', ha'⟩ := hcon _ _ hw
    have : a = a * i + p * a' := by linear_combination ha' - a * hij
    rw [this]
    exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_right _ hpI)
  let q : O ⧸ I →+* S ⧸ I.map ι := Ideal.quotientMap (I.map ι) ι Ideal.le_comap_map
  have hq : Function.Bijective q := by
    refine ⟨Ideal.quotientMap_injective' hcomap, fun z => ?_⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, w, rfl⟩ := hdense z
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ hpS
  let e := RingEquiv.ofBijective q hq
  let π : S →+* O ⧸ I := (e.symm : S ⧸ I.map ι →+* O ⧸ I).comp (Ideal.Quotient.mk _)
  have hπ : ∀ z a, π z = Ideal.Quotient.mk I a ↔ z - ι a ∈ I.map ι := by
    intro z a
    rw [← Ideal.Quotient.eq]
    exact e.symm_apply_eq
  refine ⟨π, fun z a => (hπ z a).2, fun u => ?_, fun x hx hM h1 => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : O ⧸ I)
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (O ⧸ I)ˣ) : O ⧸ I)
    have haa : a * a' - 1 ∈ I := by
      rw [← Ideal.Quotient.eq, map_mul, ha, ha', map_one, Units.mul_inv]
    obtain ⟨α, β, hab⟩ : IsCoprime (p : O) (M : O) := Nat.Coprime.cast hMp
    have hb : ∀ t : O, 1 + (t - 1) * j * β * M - t ∈ I := by
      intro t
      have : 1 + (t - 1) * j * β * M - t = (1 - t) * i + (1 - t) * j * α * p := by
        linear_combination (t - 1) * hij + (t - 1) * j * hab
      rw [this]
      exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hpI)
    obtain ⟨b, hbdef⟩ : ∃ b, b = 1 + (a - 1) * j * β * M := ⟨_, rfl⟩
    obtain ⟨b', hbdef'⟩ : ∃ b', b' = 1 + (a' - 1) * j * β * M := ⟨_, rfl⟩
    have hba : b - a ∈ I := by rw [hbdef]; exact hb a
    have hba' : b' - a' ∈ I := by rw [hbdef']; exact hb a'
    have h1 : b * b' - 1 ∈ I := by
      have : b * b' - 1 = (b - a) * b' + a * (b' - a') + (a * a' - 1) := by ring
      rw [this]
      exact I.add_mem (I.add_mem (I.mul_mem_right _ hba) (I.mul_mem_left _ hba')) haa
    have h2 : b * b' - 1 = j * (M * (β * ((a - 1) + (a' - 1) * b))) := by
      rw [hbdef', hbdef]; ring
    have h3 : b * b' - 1 ∈ Ideal.span {(p : O)} := by
      have : b * b' - 1 = i * (b * b' - 1) + (b * b' - 1) * j := by linear_combination (1 - b * b') * hij
      rw [this, ← hI]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hi (h2 ▸ Ideal.mul_mem_right _ _ hj)) (Ideal.mul_mem_mul h1 hj)
    obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton.1 h3
    obtain ⟨t, ht⟩ := exists_mul_of_coprime hMp (u := j * (β * ((a - 1) + (a' - 1) * b)))
      (h2.trans (by ring)) hw₁
    obtain ⟨y, w, hy⟩ := hlift (ι b) (ι b') (ι t) (by
      rw [← map_mul, ← map_natCast ι, ← map_mul, ← ht, map_sub, map_one]; ring)
    have hcy : c y = ι (bar b) + ((M * p : ℕ) : S) * c w := by
      rw [hy, map_add, map_mul, map_natCast, hc]
    have hN : ∀ s : S, ((M * p : ℕ) : S) * s ∈ I.map ι := fun s => by
      push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hpS)
    have hbb : bar b = 1 + bar (a - 1) * bar j * bar β * M := by
      rw [hbdef]; simp only [map_add, map_mul, map_one, map_natCast]
    have hπy : π y = u := by
      rw [← ha, hπ, hy]
      have := Ideal.add_mem _ (Ideal.mem_map_of_mem ι hba) (hN w)
      convert this using 1
      rw [map_sub]; ring
    have hπc : π (c y) = 1 := by
      rw [← map_one (Ideal.Quotient.mk I), hπ, hcy]
      have h4 : bar b - 1 ∈ I := by
        rw [hbb, add_sub_cancel_left]
        exact I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_left _ hbj))
      have := Ideal.add_mem _ (Ideal.mem_map_of_mem ι h4) (hN (c w))
      convert this using 1
      rw [map_sub]; ring
    let y' : Sˣ := Units.map (c : S →* S) y
    have hy' : (y' : S) = c y := rfl
    have hy'' : c y * ((y'⁻¹ : Sˣ) : S) = 1 := y'.mul_inv
    refine ⟨y * y'⁻¹, ?_, ⟨(ι ((a - 1) * j * β) - ι (bar (a - 1) * bar j * bar β) + p * (w - c w)) * (y'⁻¹ : Sˣ), ?_⟩, ?_⟩
    · have := congrArg c hy''
      rw [map_mul, hcc, map_one] at this
      rw [Units.val_mul, map_mul]
      linear_combination ((y : S) * c ((y'⁻¹ : Sˣ) : S)) * hy'' + this
    · have e1 : ι b = 1 + ι ((a - 1) * j * β) * M := by
        rw [hbdef, map_add, map_one, map_mul, map_natCast]
      have e2 : ι (bar b) = 1 + ι (bar (a - 1) * bar j * bar β) * M := by
        rw [hbb, map_add, map_one, map_mul, map_natCast]
      rw [Units.val_mul]
      push_cast at hy hcy
      linear_combination hy'' + ((y'⁻¹ : Sˣ) : S) * (hy - hcy + e1 - e2)
    · have := congrArg π hy''
      rw [map_mul, hπc, one_mul, map_one] at this
      rw [Units.val_mul, map_mul, this, mul_one, hπy]
  · obtain ⟨w, hw⟩ := hM
    rw [← map_one (Ideal.Quotient.mk I), hπ, map_one] at h1
    have h2 : c x - 1 ∈ (I.map bar).map ι := by
      have : I.map ι ≤ ((I.map bar).map ι).comap c := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, Ideal.mem_comap, hc]
        exact Ideal.mem_map_of_mem ι (Ideal.mem_map_of_mem bar ha)
      have := this h1
      rwa [Ideal.mem_comap, map_sub, map_one] at this
    obtain ⟨w₁, hw₁⟩ := hmul _ (Ideal.mem_map_of_mem ι hi) _ h2
    obtain ⟨w₂, hw₂⟩ := hmul _ h1 _ (Ideal.mem_map_of_mem ι hj)
    have hij' : ι i + ι j = 1 := by rw [← map_add, hij, map_one]
    refine exists_mul_of_coprime hMp hw (w := w₂ - x * w₁) ?_
    linear_combination hw₂ - x * hw₁ - (x - 1) * hij' + ι i * hx
end GlobalTheory.TwistChar
