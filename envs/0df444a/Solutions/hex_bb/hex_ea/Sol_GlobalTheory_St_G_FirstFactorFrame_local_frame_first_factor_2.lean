-- Prove2me | solution 2 for GlobalTheory.St.G.FirstFactorFrame.local_frame_first_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:58.839486+00:00
-- url     : https://prove2.me/submissions/8bf758cd-9ab1-4f25-ba73-f9943641e7d8

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
import Theorems.hex_85.hex_8d.Thm_GlobalTheory_St_G_FirstFactorFrame_resChar_residue
import Theorems.hex_79.hex_fc.Thm_GlobalTheory_St_G_FirstFactorFrame_afsplitIE_mem_OAd
import Theorems.hex_1b.hex_bf.Thm_GlobalTheory_St_G_FirstFactorFrame_fst_of_sig
import Theorems.hex_a1.hex_86.Thm_GlobalTheory_St_G_FirstFactorFrame_snd_of_e
import Theorems.hex_0d.hex_ec.Thm_GlobalTheory_St_G_FirstFactorFrame_hR_snd_zero
import Theorems.hex_13.hex_07.Thm_GlobalTheory_St_G_FirstFactorFrame_fst_mulVec
import Theorems.hex_93.hex_b5.Thm_GlobalTheory_St_G_FirstFactorFrame_fst_dual
import Theorems.hex_4c.hex_63.Thm_GlobalTheory_St_G_FirstFactorFrame_fst_pair_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ba.hex_7f.Thm_GlobalTheory_T_first_components_basis_local_lattice_split
import Theorems.hex_db.hex_cf.Thm_GlobalTheory_T_hermitian_local_level_unitriangular_iff
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_T_split_place_lattice_components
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
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstFactorFrame
namespace GlobalTheory.St.G.FirstFactorFrame
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (t : ℕ) (v : HeightOneSpectrum (𝓞 F)) (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F), (∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x)) → (∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) → (∀ x, x ∈ intV E v ↔ (sp x).1 ∈ v.adicCompletionIntegers F ∧ (sp x).2 ∈ v.adicCompletionIntegers F) → ∀ (g : ℕ), IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {((g : ℕ) : v.adicCompletionIntegers F)} → ∀ (L : Submodule (𝓞 E) (Fin n → E)), IsLat L → ∀ (e : E ⊗[F] v.adicCompletion F), sp e = (1, 0) → ∀ (b bd : Fin n → Fin n → E ⊗[F] v.adicCompletion F), (∀ i, b i ∈ loc v L) → (∀ i, bd i ∈ loc v L) → (∀ i, b i = e • b i) → (∀ i, bd i = sigR cm.sig (v.adicCompletion F) e • bd i) → (∀ i j, ∃ s ∈ intV E v, hR cm.sig J (v.adicCompletion F) (bd i) (b j) - (if i = j then e else 0) = (g : E ⊗[F] v.adicCompletion F) * s) → (∀ y ∈ loc v L, InModL (loc v L) g (Set.range b ∪ Set.range bd) y) → ∀ (psi : E ⊗[F] Ad F → ℂ), (∀ x y, psi (x + y) = psi x * psi y) → (∀ x ∈ OAd F E, psi x = 1) → (∃ a ∈ intV E v, psi (Formalism.UG.P.afsplitIE v (algebraMap F (E ⊗[F] v.adicCompletion F) ((g : F)⁻¹) * (e * a))) ≠ 1) → ∃ (fr : GL (Fin n) (v.adicCompletion F)) (ψ : AddChar (kv F v) ℂ), ψ ≠ 1 ∧ (∀ x : Fin n → v.adicCompletion F, (∃ y ∈ loc v L, ∀ c, (sp (y c)).1 = x c) ↔ ∀ c, ((fr⁻¹ : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)).mulVec x c ∈ v.adicCompletionIntegers F) ∧ ∀ y ∈ levelVL cm.sig J v L, ((∀ i : Fin n, InModL (loc v L) g (b '' {j | j.1 < i.1}) ((y.1 - 1) *ᵥ b i)) ↔ InJ n t n false (redM F v ((fr⁻¹ * bc ((RingHom.fst _ _).comp sp.toRingHom) y * fr : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)))) ∧ ((∀ i : Fin n, InModL (loc v L) g (b '' {j | j.1 < i.1}) ((y.1 - 1) *ᵥ b i)) → psi (Formalism.UG.P.afsplitIE v (algebraMap F (E ⊗[F] v.adicCompletion F) ((g : F)⁻¹) * supSum (hR cm.sig J (v.adicCompletion F)) b bd y.1)) = lamJ ψ (fun _ => 1) n t 0 n (redM F v ((fr⁻¹ * bc ((RingHom.fst _ _).comp sp.toRingHom) y * fr : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)))) := by
  intro F E _ _ _ _ _ _ cm n J hJ hdet t v sp hsig halg hint g hgmax L hL e he b bd hb hbd hbe hbde hdual hspan
    psi hpsi_add hpsi_int hne
  have hbd1 : ∀ i a, (sp (bd i a)).1 = 0 := fun i a => fst_of_sig cm.sig sp hsig e he (bd i) (hbde i) a
  have hb2 : ∀ j a, (sp (b j a)).2 = 0 := fun j a => snd_of_e sp e he (b j) (hbe j) a
  obtain ⟨fr, hfr, hlat⟩ := GlobalTheory.T.first_components_basis_local_lattice_split F E cm n J hJ hdet v sp hsig halg hint g hgmax L hL b (Set.range bd) hb
    (by rintro x ⟨i, rfl⟩ a; exact hbd1 i a) hspan
  have hpsi0 : psi 0 = 1 := hpsi_int 0 (zero_mem _)
  have hgF : (g : F) ≠ 0 := by
    intro h0
    obtain ⟨a, -, ha⟩ := hne
    apply ha
    rw [h0, _root_.inv_zero, map_zero, zero_mul, map_zero, hpsi0]
  set u := algebraMap F (E ⊗[F] v.adicCompletion F) ((g : F)⁻¹) with hu
  have hug : u * (g : E ⊗[F] v.adicCompletion F) = 1 := by
    rw [hu, ← map_natCast (algebraMap F (E ⊗[F] v.adicCompletion F)), ← map_mul, inv_mul_cancel₀ hgF, map_one]
  let Fk : v.adicCompletion F → ℂ := fun x => psi (Formalism.UG.P.afsplitIE v (u * sp.symm (x, 0)))
  have hFadd : ∀ x y, Fk (x + y) = Fk x * Fk y := by
    intro x y
    simp only [Fk]
    rw [← hpsi_add, ← map_add, ← mul_add, ← map_add, Prod.mk_add_mk, add_zero]
  have hFg : ∀ w ∈ v.adicCompletionIntegers F, Fk ((g : v.adicCompletion F) * w) = 1 := by
    intro w hw
    simp only [Fk]
    have h1 : sp.symm ((g : v.adicCompletion F) * w, 0) = (g : E ⊗[F] v.adicCompletion F) * sp.symm (w, 0) := by
      apply sp.injective
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, map_natCast]
      ext <;> simp
    rw [h1, ← mul_assoc, hug, one_mul]
    apply hpsi_int
    apply afsplitIE_mem_OAd
    rw [hint, RingEquiv.apply_symm_apply]
    exact ⟨hw, zero_mem _⟩
  let f : v.adicCompletionIntegers F → ℂ := fun r => Fk r
  have hfadd : ∀ a b, f (a + b) = f a * f b := fun a b => by
    simp only [f]
    push_cast
    exact hFadd _ _
  have hfm : ∀ a ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F), f a = 1 := by
    intro a ha
    rw [hgmax, Ideal.mem_span_singleton'] at ha
    obtain ⟨w, rfl⟩ := ha
    simp only [f]
    push_cast
    rw [mul_comm]
    exact hFg _ w.2
  refine ⟨fr, resChar f hfadd hfm, ?_, hlat, ?_⟩
  · obtain ⟨a, ha, hne'⟩ := hne
    have ha1 := ((hint a).1 ha).1
    intro h1
    apply hne'
    have h2 := resChar_residue f hfadd hfm ⟨(sp a).1, ha1⟩
    rw [h1, AddChar.one_apply] at h2
    have hea : e * a = sp.symm ((sp a).1, 0) := by
      apply sp.injective
      rw [map_mul, he, RingEquiv.apply_symm_apply]
      ext <;> simp
    rw [hea]
    exact h2.symm
  · intro y hy
    obtain ⟨hMint, hiff⟩ := GlobalTheory.T.hermitian_local_level_unitriangular_iff F E cm n J hJ hdet v sp hsig halg hint g hgmax L hL b fr hb hb2 hfr hlat t y hy
    refine ⟨hiff, fun _ => ?_⟩

    choose s hs hsd using hdual
    have hs1 : ∀ i l, (sp (s i l)).1 ∈ v.adicCompletionIntegers F := fun i l => ((hint _).1 (hs i l)).1
    have hcol := fst_mulVec sp y b fr hfr
    generalize (fr⁻¹ * bc ((RingHom.fst _ _).comp sp.toRingHom) y * fr : GL (Fin n) (v.adicCompletion F)) = Mg at hMint hcol ⊢
    set M : Matrix (Fin n) (Fin n) (v.adicCompletion F) := (Mg : Matrix (Fin n) (Fin n) (v.adicCompletion F)) with hMdef
    have hform1 := (GlobalTheory.T.split_place_lattice_components F E cm n J hJ hdet v sp hsig halg).2.2
    have hdual1 : ∀ i l, (sp (hR cm.sig J (v.adicCompletion F) (bd i) (b l))).1 =
        (if i = l then 1 else 0) + (g : v.adicCompletion F) * (sp (s i l)).1 :=
      fun i l => fst_dual sp e he (i = l) _ _ g (hsd i l)
    have hfirst : ∀ i j, (sp (hR cm.sig J (v.adicCompletion F) (bd i) (y.1 *ᵥ b j))).1 =
        ∑ l, M l j * (sp (hR cm.sig J (v.adicCompletion F) (bd i) (b l))).1 := by
      intro i j
      rw [hform1]
      simp only [hform1, hcol]
      exact fst_pair_sum _ _ _ M j

    have hMj : ∀ i : Fin n, ∀ hi : i.1 + 1 < n,
        (sp (hR cm.sig J (v.adicCompletion F) (bd i) (y.1 *ᵥ b ⟨i.1 + 1, hi⟩))).1 =
        M i ⟨i.1 + 1, hi⟩ + (g : v.adicCompletion F) * ∑ l, M l ⟨i.1 + 1, hi⟩ * (sp (s i l)).1 := by
      intro i hi
      rw [hfirst]
      simp only [hdual1, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    set R0 : v.adicCompletion F := ∑ i : Fin n, if hi : i.1 + 1 < n then M i ⟨i.1 + 1, hi⟩ else 0 with hR0
    set W0 : v.adicCompletion F :=
      ∑ i : Fin n, if hi : i.1 + 1 < n then ∑ l, M l ⟨i.1 + 1, hi⟩ * (sp (s i l)).1 else 0 with hW0
    have hsup : supSum (hR cm.sig J (v.adicCompletion F)) b bd y.1 =
        sp.symm (R0 + (g : v.adicCompletion F) * W0, 0) := by
      apply sp.injective
      rw [RingEquiv.apply_symm_apply]
      unfold supSum
      rw [map_sum]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum, hR0, hW0, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · exact hMj i hi
        · simp
      · rw [Prod.snd_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · exact hR_snd_zero cm.sig sp hsig J _ _ (hbd1 i)
        · simp
    have hW0i : W0 ∈ v.adicCompletionIntegers F := by
      rw [hW0]
      refine sum_mem fun i _ => ?_
      split_ifs with hi
      · exact sum_mem fun l _ => mul_mem (hMint l _) (hs1 i l)
      · exact zero_mem _
    have hr : ∀ i : Fin n, (if hi : i.1 + 1 < n then M i ⟨i.1 + 1, hi⟩ else 0) ∈ v.adicCompletionIntegers F := by
      intro i
      split_ifs
      · exact hMint _ _
      · exact zero_mem _
    have hR0i : R0 ∈ v.adicCompletionIntegers F := by
      rw [hR0]; exact sum_mem fun i _ => hr i
    have hsumres : (∑ x : Fin n, ∑ y : Fin n,
        if (x : ℕ) + 1 = y ∧ (y : ℕ) < n ∧ (y : ℕ) ≠ n then redM F v M x y else 0) =
        IsLocalRing.residue _ (⟨R0, hR0i⟩ : v.adicCompletionIntegers F) := by
      have hsub : (⟨R0, hR0i⟩ : v.adicCompletionIntegers F) = ∑ i, ⟨_, hr i⟩ := Subtype.ext (by simp [hR0])
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 + 1 < n
      · rw [Finset.sum_eq_single ⟨x.1 + 1, hx⟩]
        · rw [if_pos ⟨rfl, hx, by omega⟩]
          simp only [redM, dif_pos (hMint x _)]
          congr 1
          exact Subtype.ext (by simp [hx])
        · intro y _ hy
          rw [if_neg]
          rintro ⟨h1, -, -⟩
          exact hy (Fin.ext h1.symm)
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · have h0 : (⟨_, hr x⟩ : v.adicCompletionIntegers F) = 0 := Subtype.ext (by simp [hx])
          rw [h0, map_zero]
        · intro y _
          rw [if_neg]
          rintro ⟨h1, h2, -⟩
          omega
    rw [hsup]
    change Fk (R0 + (g : v.adicCompletion F) * W0) = _
    rw [hFadd, hFg _ hW0i, mul_one]
    unfold lamJ
    rw [Finset.prod_range_zero, mul_one, hsumres, resChar_residue]
end GlobalTheory.St.G.FirstFactorFrame
