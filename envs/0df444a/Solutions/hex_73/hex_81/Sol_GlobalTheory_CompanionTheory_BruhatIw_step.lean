-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BruhatIw.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:33:22.713483+00:00
-- url     : https://prove2.me/submissions/663d4065-1897-42d5-87fb-2dcef5dbbcd8

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_8f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecomposition
import Theorems.hex_5e.hex_2d.Thm_GlobalTheory_CompanionTheory_BruhatIw_row_isotropic
import Theorems.hex_06.hex_1b.Thm_GlobalTheory_CompanionTheory_BruhatIw_row_ne_zero
import Theorems.hex_9a.hex_ca.Thm_GlobalTheory_CompanionTheory_BruhatIw_trU_trU
import Theorems.hex_1a.hex_e4.Thm_GlobalTheory_CompanionTheory_BruhatIw_trU_mul
import Theorems.hex_8e.hex_6d.Thm_GlobalTheory_CompanionTheory_BruhatIw_trU_one
import Theorems.hex_a5.hex_a6.Thm_GlobalTheory_CompanionTheory_BruhatIw_exists_eich
import Theorems.hex_1d.hex_12.Thm_GlobalTheory_CompanionTheory_BruhatIw_eich_row_pivot
import Theorems.hex_66.hex_0b.Thm_GlobalTheory_CompanionTheory_BruhatIw_eich_col_pivot
import Theorems.hex_c0.hex_6c.Thm_GlobalTheory_CompanionTheory_BruhatIw_eich_fix
import Theorems.hex_8f.hex_56.Thm_GlobalTheory_CompanionTheory_BruhatIw_eich_lower
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_CompanionTheory_BruhatIw_inv_fix
import Theorems.hex_32.hex_67.Thm_GlobalTheory_CompanionTheory_BruhatIw_IsoAt_trU
import Theorems.hex_8c.hex_cf.Thm_GlobalTheory_CompanionTheory_BruhatIw_IsoAt_mul_fix
import Theorems.hex_73.hex_ec.Thm_GlobalTheory_CompanionTheory_BruhatIw_clear_row
import Theorems.hex_09.hex_81.Thm_GlobalTheory_CompanionTheory_BruhatIw_val_div_le
import Theorems.hex_59.hex_38.Thm_GlobalTheory_CompanionTheory_BruhatIw_val_div_lt
import Theorems.hex_80.hex_4e.Thm_GlobalTheory_CompanionTheory_BruhatIw_exists_pivot
import Theorems.hex_f9.hex_83.Thm_GlobalTheory_CompanionTheory_BruhatIw_iso_scale
import Theorems.hex_f6.hex_13.Thm_GlobalTheory_CompanionTheory_BruhatIw_eich_mem_iw
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatIw
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
namespace GlobalTheory.CompanionTheory.BruhatIw
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (g : GU σ n) {k : ℕ}
    (hk : 2 * k + 1 < n) (hr : RedU g k) :
    ∃ b i g' : GU σ n, IsBorelU b ∧ i ∈ IwU σ n ∧ g = b * g' * i ∧ RedU g' (k + 1) := by
  classical
  obtain ⟨a, hav⟩ : ∃ a : Fin n, a.val = n - 1 - k := ⟨⟨n - 1 - k, by omega⟩, rfl⟩
  have ha : a ≠ a.rev := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_rev] at this
    omega
  have hfinA : ∀ b : Fin n, (b.val < k ∨ n ≤ b.val + k) → a ≠ b := by
    rintro b hb rfl
    omega
  have hfinR : ∀ b : Fin n, (b.val < k ∨ n ≤ b.val + k) → (b.rev.val < k ∨ n ≤ b.rev.val + k) := by
    intro b hb
    have := b.isLt
    rw [Fin.val_rev]
    omega
  obtain ⟨p, hxp, hp, hmax, hlt⟩ := exists_pivot hσv (mat g a) (row_ne_zero g a) (row_isotropic g ha)
  obtain ⟨u, hu⟩ : ∃ u, u = mat g a p := ⟨_, rfl⟩
  rw [← hu] at hxp
  rw [← hu] at hmax hlt
  obtain ⟨z, hz⟩ : ∃ z : Fin n → L, z = fun c => mat g a c / u := ⟨_, rfl⟩
  have hzp : z p = 1 := by rw [hz]; show mat g a p / u = 1; rw [← hu]; exact div_self hxp
  have hziso : ∑ c, z c * σ (z c.rev) = 0 := by
    rw [hz]; exact iso_scale hxp (row_isotropic g ha)
  obtain ⟨T, hT⟩ := exists_eich hσ hp hzp hziso
  have hTI : T ∈ IwU σ n := eich_mem_iw hσv hT (fun c => by rw [hz]; exact val_div_le hxp (hmax c))
    (fun c hc => by rw [hz]; exact val_div_lt hxp (hlt c hc))
  have hrow1 : ∀ l, mat g a l = u * mat T p l := by
    intro l
    rw [hT, eich_row_pivot, hz]
    show mat g a l = u * (mat g a l / u)
    field_simp
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = g * T⁻¹ := ⟨_, rfl⟩
  have h1 : ∀ j, mat g₁ a j = if p = j then u else 0 := by
    rw [hg₁]; exact clear_row hrow1
  have hfin : ∀ b c, (b.val < k ∨ n ≤ b.val + k) → IsoAt (mat g) b c →
      mat g a c = 0 ∧ mat g a c.rev = 0 := fun b c hb hbc =>
    ⟨hbc.2.2 a (hfinA b hb), hbc.rev.2.2 a (hfinA b.rev (hfinR b hb))⟩
  have hpne : ∀ b c, (b.val < k ∨ n ≤ b.val + k) → IsoAt (mat g) b c → p ≠ c := by
    rintro b c hb hbc rfl
    exact hxp (hu.trans (hfin b p hb hbc).1)
  have hiso1 : ∀ b c, (b.val < k ∨ n ≤ b.val + k) → IsoAt (mat g) b c → IsoAt (mat g₁) b c := by
    intro b c hb hbc
    obtain ⟨e1, e2⟩ := hfin b c hb hbc
    have hf := eich_fix σ (c := c) hzp (by rw [hz]; simp [e1]) (by rw [hz]; simp [e2])
    rw [← hT] at hf
    obtain ⟨r, s⟩ := inv_fix hf.1 hf.2
    rw [hg₁]
    exact hbc.mul_fix r s
  obtain ⟨G, hG⟩ : ∃ G, G = trU g₁ := ⟨_, rfl⟩
  have hGe : ∀ i j, mat G i j = mat g₁ j i := by intro i j; rw [hG]; rfl
  have hGa : mat G p a = u := by rw [hGe, h1]; simp
  obtain ⟨z', hz'⟩ : ∃ z' : Fin n → L, z' = fun c => mat G p c / u := ⟨_, rfl⟩
  have hz'a : z' a = 1 := by rw [hz']; show mat G p a / u = 1; rw [hGa]; exact div_self hxp
  have hz'iso : ∑ c, z' c * σ (z' c.rev) = 0 := by
    rw [hz']; exact iso_scale hxp (row_isotropic G hp)
  have hz'0 : ∀ b : Fin n, (b.val < k ∨ n ≤ b.val + k) → z' b = 0 := by
    intro b hb
    obtain ⟨c, hbc⟩ := hr b hb
    rw [hz']
    show mat G p b / u = 0
    rw [hGe, (hiso1 b c hb hbc).2.1 p (hpne b c hb hbc), zero_div]
  obtain ⟨T', hT'⟩ := exists_eich hσ ha hz'a hz'iso
  have hrow2 : ∀ l, mat G p l = u * mat T' a l := by
    intro l
    rw [hT', eich_row_pivot, hz']
    show mat G p l = u * (mat G p l / u)
    field_simp
  obtain ⟨G₂, hG₂⟩ : ∃ G₂, G₂ = G * T'⁻¹ := ⟨_, rfl⟩
  have h2 : ∀ j, mat G₂ p j = if a = j then u else 0 := by
    rw [hG₂]; exact clear_row hrow2
  have hinvcol : ∀ i, mat T'⁻¹ i a = if i = a then 1 else 0 := by
    intro i
    rw [← sum_inv_mul T' i a]
    simp [hT', eich_col_pivot σ ha hz'a]
  have h3 : ∀ i, mat G₂ i a = mat G i a := by
    intro i
    rw [hG₂, mat_mul_apply]
    simp [hinvcol]
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = trU G₂ := ⟨_, rfl⟩
  have hg₂e : ∀ i j, mat g₂ i j = mat G₂ j i := by intro i j; rw [hg₂]; rfl
  have hIso : IsoAt (mat g₂) a p := by
    refine ⟨?_, fun j hj => ?_, fun i hi => ?_⟩
    · rw [hg₂e, h2, if_pos rfl]; exact hxp
    · rw [hg₂e, h3, hGe, h1, if_neg (Ne.symm hj)]
    · rw [hg₂e, h2, if_neg (Ne.symm hi)]
  have hiso2 : ∀ b c, (b.val < k ∨ n ≤ b.val + k) → IsoAt (mat g) b c → IsoAt (mat g₂) b c := by
    intro b c hb hbc
    have hf := eich_fix σ (c := b) hz'a (hz'0 b hb) (hz'0 b.rev (hfinR b hb))
    rw [← hT'] at hf
    obtain ⟨r, s⟩ := inv_fix hf.1 hf.2
    have i1 : IsoAt (mat G) c b := by rw [hG]; exact (hiso1 b c hb hbc).trU
    have i2 := i1.mul_fix r s
    rw [← hG₂] at i2
    rw [hg₂]
    exact i2.trU
  have hB : IsBorelU (trU T') := by
    intro i j hji
    show mat T' j i = 0
    rw [hT']
    refine eich_lower σ (fun c hc => hz'0 c (Or.inr ?_)) hji
    have := Fin.lt_def.1 hc
    omega
  refine ⟨trU T', T, g₂, hB, hTI, ?_, fun b hb => ?_⟩
  · have e : trU T' * g₂ = g₁ := by
      rw [hg₂, hG₂, trU_mul, ← mul_assoc, ← trU_mul, inv_mul_cancel, trU_one, one_mul, hG, trU_trU]
    rw [e, hg₁, inv_mul_cancel_right]
  · by_cases hbk : b.val < k ∨ n ≤ b.val + k
    · obtain ⟨c, hc⟩ := hr b hbk
      exact ⟨c, hiso2 b c hbk hc⟩
    · have : b = a ∨ b = a.rev := by
        have := b.isLt
        simp only [Fin.ext_iff, Fin.val_rev]
        omega
      rcases this with rfl | rfl
      · exact ⟨p, hIso⟩
      · exact ⟨p.rev, hIso.rev⟩
end GlobalTheory.CompanionTheory.BruhatIw
