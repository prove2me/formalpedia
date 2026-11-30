-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.harm_of_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:23:08.212217+00:00
-- url     : https://prove2.me/submissions/02a0e188-9479-4819-91cb-fe685e3e5f0d

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_52.hex_db.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_T_mono
import Theorems.hex_ea.hex_c6.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_blocks
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6b.hex_94.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_card_filter_lt
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
theorem _root_.solution (lam : Fin n → ℤ) (hl : Antitone lam) (ν : Fin n → ℤ) (hν : Antitone ν)
    (π : Equiv.Perm (Fin n))
    (h : ∀ b, ν b = 2 * lam (π b) + ((n : ℤ) - 1) - ((π b : ℕ) : ℤ) - ((b : ℕ) : ℤ)) :
    ν ∈ harmZ lam := by
  classical
  set f : ℕ → ℕ := fun i => if h : i < n then (π ⟨i, h⟩ : ℕ) else 0 with hfdef
  set g : ℕ → ℤ := fun i => if h : i < n then lam (π ⟨i, h⟩) else 0 with hgdef
  have hfv : ∀ a : Fin n, f a = π a := fun a => by simp only [hfdef, dif_pos a.2]
  have hgv : ∀ a : Fin n, g a = lam (π a) := fun a => by simp only [hgdef, dif_pos a.2]
  have hfn : ∀ i, i < n → f i < n := fun i hi => by
    have := hfv ⟨i, hi⟩
    simp only at this
    rw [this]
    exact (π ⟨i, hi⟩).2
  have hinj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj e
    have h1 := hfv ⟨i, hi⟩
    have h2 := hfv ⟨j, hj⟩
    simp only at h1 h2
    rw [h1, h2] at e
    have := π.injective (Fin.ext e)
    exact congrArg Fin.val this
  have H : ∀ i, i + 1 < n → f i < f (i + 1) ∨ (f (i + 1) + 1 = f i ∧ g i = g (i + 1)) := by
    intro i hi
    have h1 : ν ⟨i + 1, hi⟩ ≤ ν ⟨i, by omega⟩ := hν (Fin.mk_le_mk.2 (by omega))
    rw [h ⟨i, by omega⟩, h ⟨i + 1, hi⟩] at h1
    have e1 := hfv ⟨i, by omega⟩
    have e2 := hfv ⟨i + 1, hi⟩
    have e3 := hgv ⟨i, by omega⟩
    have e4 := hgv ⟨i + 1, hi⟩
    simp only at e1 e2 e3 e4 h1
    rw [e1, e2, e3, e4]
    set x := π ⟨i, by omega⟩ with hx
    set y := π ⟨i + 1, hi⟩ with hy
    by_cases hlt : (x : ℕ) < y
    · exact Or.inl hlt
    · right
      have hne : x ≠ y := fun e => by
        have := π.injective e
        have := congrArg Fin.val this
        simp only at this
        omega
      have hne' : (x : ℕ) ≠ y := fun e => hne (Fin.ext e)
      have hyx : y ≤ x := Fin.le_def.2 (by omega)
      have hlam := hl hyx
      push_cast at h1
      omega
  have H1 : ∀ i, i + 1 < n → f i < f (i + 1) ∨ f (i + 1) + 1 = f i :=
    fun i hi => (H i hi).imp id And.left
  have hm := T_mono n f H1
  have gconst : ∀ c d, c ≤ d → d < n → f c + c = f d + d → g c = g d := by
    intro c d hcd
    induction d, hcd using Nat.le_induction with
    | base => intro _ _; rfl
    | succ d hd ih =>
      intro hdn e
      have m1 := hm c d hd (by omega)
      have m2 := hm d (d + 1) (by omega) hdn
      rcases H d hdn with h1 | ⟨h1, h2⟩
      · omega
      · rw [ih (by omega) (by omega), h2]
  have hlam : ∀ b : Fin n, lam (π b) = lam b := by
    intro b
    obtain ⟨p, q, h1, h2, h3, chp, chq, hs⟩ := blocks n f hfn hinj H1 b b.2
    have hb := hfv b
    have hpb := hfv (π b)
    have hlow := (chp (f b) (hfn b b.2))
    have hhigh := (chq (f b) (hfn b b.2)).1 (by omega)
    have hT : f (f b) + f b = f b + b := by
      have : ¬ f (f b) + f b < f b + b := fun hc => by
        have := hlow.2 hc
        omega
      omega
    have hff : f (f b) = b := by omega
    rw [hb] at hff
    rw [hpb] at hff
    have hpp : π (π b) = b := Fin.ext hff
    have hg1 := hgv b
    have hg2 := hgv (π b)
    rw [hpp] at hg2
    rw [← hg1, ← hg2]
    have e : ((π b : Fin n) : ℕ) = f b := hb.symm
    rw [e]
    rcases le_total (b : ℕ) (f b) with h4 | h4
    · exact gconst b (f b) h4 (hfn b b.2) hT.symm
    · exact (gconst (f b) b h4 b.2 hT).symm
  have hcl : ∀ b : Fin n, (univ.filter fun c : Fin n => f c + c < f b + b).card < n := by
    intro b
    have := Finset.card_lt_univ_of_notMem (s := univ.filter fun c : Fin n => f c + c < f b + b) (x := b)
      (by simp)
    simpa using this
  set lev : Fin n → Fin n := fun b => ⟨_, hcl b⟩ with hlev
  have hlevlt : ∀ a b : Fin n, (lev a : ℕ) < lev b ↔ f a + a < f b + b := by
    intro a b
    constructor
    · intro h1
      by_contra hc
      have hsub : (univ.filter fun c : Fin n => f c + c < f b + b) ⊆
          (univ.filter fun c : Fin n => f c + c < f a + a) := by
        intro c hc'
        have := (Finset.mem_filter.1 hc').2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
      have := Finset.card_le_card hsub
      simp only [hlev] at h1
      omega
    · intro h1
      show (univ.filter fun c : Fin n => f c + c < f a + a).card <
        (univ.filter fun c : Fin n => f c + c < f b + b).card
      refine Finset.card_lt_card ⟨fun c hc' => ?_, fun hsub => ?_⟩
      · have := (Finset.mem_filter.1 hc').2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
      · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ a, h1⟩)
        have := (Finset.mem_filter.1 this).2
        omega
  have hIs : IsLev lam (fun a => (lev a : ℕ)) := by
    refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
    · by_contra hc
      have h1 := (hlevlt b a).1 (by simpa using hc)
      have := hm a b hab b.2
      omega
    · have h1 : ¬ f a + a < f b + b := fun hc => by
        have := (hlevlt a b).2 hc
        simp only at hab
        omega
      have h2 : ¬ f b + b < f a + a := fun hc => by
        have := (hlevlt b a).2 hc
        simp only at hab
        omega
      have h3 : f a + a = f b + b := by omega
      rw [← hlam a, ← hlam b, ← hgv a, ← hgv b]
      rcases le_total (a : ℕ) b with h4 | h4
      · exact gconst a b h4 b.2 h3
      · exact (gconst b a h4 a.2 h3.symm).symm
  simp only [harmZ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨lev, hIs, ?_⟩
  funext b
  obtain ⟨p, q, h1, h2, h3, chp, chq, hs⟩ := blocks n f hfn hinj H1 b b.2
  have c1 : (univ.filter fun c : Fin n => (lev c : ℕ) < lev b).card = p := by
    rw [← card_filter_lt (show p ≤ n by omega)]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlevlt c b, chp c c.2]
  have c2 : (univ.filter fun c : Fin n => (lev b : ℕ) < lev c).card + q = n := by
    have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun c : Fin n => (c : ℕ) < q)
    rw [card_filter_lt h3] at h4
    have h5 : (univ.filter fun c : Fin n => (lev b : ℕ) < lev c) =
        univ.filter fun c : Fin n => ¬ (c : ℕ) < q := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlevlt b c, chq c c.2]
      omega
    rw [h5]
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    omega
  simp only [muZ]
  rw [c1, h b, hlam b, ← hfv b]
  have c3 : ((univ.filter fun c : Fin n => (lev b : ℕ) < lev c).card : ℤ) = (n : ℤ) - q := by omega
  rw [c3]
  omega
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
