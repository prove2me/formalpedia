-- Prove2me | solution 1 for GlobalTheory.LoopC.GramSize.cell_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:25.472028+00:00
-- url     : https://prove2.me/submissions/372b2a49-be0d-4eeb-ba7e-6d4fa78fad50

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
import Theorems.hex_4d.hex_a4.Thm_GlobalTheory_LoopC_GramSize_sub_mul
import Theorems.hex_59.hex_31.Thm_GlobalTheory_LoopC_GramSize_det_up
import Theorems.hex_0f.hex_f9.Thm_GlobalTheory_LoopC_GramSize_det_lo_mul
import Theorems.hex_4f.hex_c8.Thm_GlobalTheory_LoopC_GramSize_lead_inv
import Theorems.hex_4e.hex_62.Thm_GlobalTheory_LoopC_GramSize_det_mono_sq
import Theorems.hex_0a.hex_c0.Thm_GlobalTheory_LoopC_GramSize_det_OM_sq
import Theorems.hex_fd.hex_ee.Thm_GlobalTheory_LoopC_GramSize_last_block
import Theorems.hex_43.hex_73.Thm_GlobalTheory_LoopC_GramSize_prod_tail
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_8f.Thm_GlobalTheory_LoopV_Cell_ptMat_monomial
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
variable {K : Type} [Field K] {N n : ℕ}
namespace GlobalTheory.LoopC.GramSize
theorem _root_.solution {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (p : Point K (r + 1))
    (hp : IsInCell (ZhatOM Z) p) :
    ∃ (b₀ : Fin (r + 1)) (l : ℕ) (a t : K), l ≤ r ∧ a ≠ 0 ∧ t ≠ 0 ∧
      ((Z.submatrix Fin.castSucc id).submatrix id b₀.succAbove).det ^ 2 = (a * t ^ (r - l)) ^ 2 ∧
      leadMinorE Z l ^ 2 = a ^ 2 ∧ leadMinorE Z (r + 1) ^ 2 = (a * t ^ (r + 1 - l)) ^ 2 := by
  obtain ⟨L, U, hL, hU, hZ⟩ := hp
  obtain ⟨σ, d, hd, hw⟩ := GlobalTheory.LoopV.Cell.ptMat_monomial p
  have hpne : p.1 ≠ [] := by
    intro hnil
    have hs := p.2.2
    rw [hnil] at hs
    simp at hs
  obtain ⟨l, t, hl, ht, h0, ht'⟩ := last_block p.1 p.2.1 hpne
  rw [p.2.2] at hl ht'
  have hent : ∀ i j : Fin (r + 1), ptMat p i j = ptEntry p.1 i.val j.val := fun _ _ => rfl
  have hσlast : ∀ i : Fin (r + 1), ∀ _hi : l ≤ i.val, σ i = ⟨r + l - i.val, by have := i.isLt; omega⟩ ∧ d i = t := by
    intro i hi
    have hi2 := i.isLt
    have hval : ptMat p i ⟨r + l - i.val, by omega⟩ = t := by
      rw [hent]
      exact ht' _ _ hi (show l ≤ r + l - i.val by omega) (show i.val + (r + l - i.val) + 1 = r + 1 + l by omega)
    rw [hw] at hval
    by_cases hc : (⟨r + l - i.val, by omega⟩ : Fin (r + 1)) = σ i
    · rw [if_pos hc] at hval
      exact ⟨hc.symm, hval⟩
    · rw [if_neg hc] at hval
      exact absurd hval.symm ht
  have hσfirst : ∀ i : Fin (r + 1), i.val < l → (σ i).val < l := by
    intro i hi
    by_contra hc
    push_neg at hc
    have hz := h0 i.val (σ i).val hi hc
    rw [← hent, hw, if_pos rfl] at hz
    exact hd i hz
  obtain ⟨e, he⟩ : ∃ e : ℕ → K, ∀ k (hk : k < r + 1), e k = d ⟨k, hk⟩ :=
    ⟨fun k => if hk : k < r + 1 then d ⟨k, hk⟩ else 0, fun k hk => dif_pos hk⟩
  have hde : ∀ (n : ℕ) (hn : n ≤ r + 1) (i : Fin n), d (Fin.castLE hn i) = e i.val := by
    intro n hn i
    rw [he _ (lt_of_lt_of_le i.isLt hn)]
    rfl
  have hde' : ∀ i : Fin r, d (Fin.castSucc i) = e i.val := by
    intro i
    rw [he _ (Nat.lt_succ_of_lt i.isLt)]
    rfl
  have hLM : ∀ (n : ℕ) (hn : n ≤ r + 1), leadMinorE Z n ^ 2 = leadMinorE (ptMat p) n ^ 2 := by
    intro n hn
    rw [← lead_inv hL hU (ptMat p) n, ← hZ]
    unfold leadMinorE
    rw [dif_pos hn, dif_pos hn, det_OM_sq]
  have hmono : ∀ (n : ℕ) (hn : n ≤ r + 1), (∀ i : Fin n, (σ (Fin.castLE hn i)).val < n) →
      leadMinorE (ptMat p) n ^ 2 = (∏ k ∈ Finset.range n, e k) ^ 2 := by
    intro n hn hσn
    unfold leadMinorE
    rw [dif_pos hn, det_mono_sq hw _ _ (Fin.castLE_injective hn) (Fin.castLE_injective hn)
      (fun i => ⟨⟨(σ (Fin.castLE hn i)).val, hσn i⟩, Fin.ext rfl⟩),
      Finset.prod_congr rfl (fun i _ => hde n hn i), Fin.prod_univ_eq_prod_range]
  have hlr : l ≤ r := by omega
  have hlast : σ (Fin.last r) = ⟨l, hl⟩ := by
    rw [(hσlast (Fin.last r) (by rw [Fin.val_last]; omega)).1]
    apply Fin.ext
    show r + l - (Fin.last r).val = l
    rw [Fin.val_last]
    omega
  have hσI : ∀ i : Fin r, σ (Fin.castSucc i) ≠ ⟨l, hl⟩ := by
    intro i hh
    rw [← hlast] at hh
    exact (Fin.castSucc_lt_last i).ne (σ.injective hh)
  have hrowW : ((ptMat p * U).submatrix Fin.castSucc (Fin.succAbove ⟨l, hl⟩)).det =
      ((ptMat p).submatrix Fin.castSucc (Fin.succAbove ⟨l, hl⟩)).det := by
    rw [GlobalTheory.LoopC.GramSize.sub_mul (ptMat p) U Fin.castSucc (Fin.succAbove ⟨l, hl⟩) (Fin.succAbove ⟨l, hl⟩)
      Fin.succAbove_right_injective ?_, Matrix.det_mul,
      det_up hU _ (Fin.strictMono_succAbove _), mul_one]
    intro i j k hk
    have hkb : k = ⟨l, hl⟩ := by
      by_contra hne
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne
      exact hk ⟨z, hz⟩
    rw [hkb, hw, if_neg (fun hh => hσI i hh.symm), zero_mul]
  have hcs : (Fin.castSucc : Fin r → Fin (r + 1)) = Fin.castLE (Nat.le_succ r) :=
    funext fun i => Fin.ext rfl
  have hrow : ((Z.submatrix Fin.castSucc id).submatrix id (Fin.succAbove ⟨l, hl⟩)).det ^ 2 =
      (∏ k ∈ Finset.range r, e k) ^ 2 := by
    have h1 : (Z.submatrix Fin.castSucc id).submatrix id (Fin.succAbove ⟨l, hl⟩) =
        Z.submatrix Fin.castSucc (Fin.succAbove ⟨l, hl⟩) := rfl
    rw [h1, ← det_OM_sq Z Fin.castSucc (Fin.succAbove ⟨l, hl⟩), hZ, Matrix.mul_assoc, hcs,
      det_lo_mul hL (ptMat p * U) (Nat.le_succ r), ← hcs, hrowW,
      det_mono_sq hw _ _ (Fin.castSucc_injective r) Fin.succAbove_right_injective
        (fun i => Fin.exists_succAbove_eq (hσI i)),
      Finset.prod_congr rfl (fun i _ => hde' i), Fin.prod_univ_eq_prod_range]
  have hpt : ∀ k, l ≤ k → k < r + 1 → e k = t := fun k h1 h2 => by
    rw [he k h2]
    exact (hσlast ⟨k, h2⟩ h1).2
  refine ⟨⟨l, hl⟩, l, ∏ k ∈ Finset.range l, e k, t, hlr, ?_, ht, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    rw [he k (by omega)]
    exact hd _
  · rw [hrow, prod_tail e t l r hlr (fun k h1 h2 => hpt k h1 (by omega))]
  · rw [hLM l hl.le, hmono l hl.le (fun i => hσfirst _ i.isLt)]
  · rw [hLM (r + 1) le_rfl, hmono (r + 1) le_rfl (fun i => (σ _).isLt),
      prod_tail e t l (r + 1) hl.le (fun k h1 h2 => hpt k h1 h2)]
end GlobalTheory.LoopC.GramSize
