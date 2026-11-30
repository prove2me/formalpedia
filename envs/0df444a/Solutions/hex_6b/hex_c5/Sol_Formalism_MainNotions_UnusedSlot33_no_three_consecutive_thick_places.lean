-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.no_three_consecutive_thick_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:21.702681+00:00
-- url     : https://prove2.me/submissions/9987ce67-6936-499f-83ee-ca4535b2cc6e

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_f1.hex_70.Thm_Formalism_HC_Frame_iotaInv_eq_zero_iff
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_05.hex_57.Thm_Formalism_HC_Frame_iotaInv_mul
import Theorems.hex_a0.hex_5f.Thm_Formalism_HC_Frame_iotaInv_pow
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_50.hex_bd.Thm_Formalism_HC_Frame_placeOf_snd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c2.hex_75.Thm_Formalism_Q3_CMRootsOfUnity_no_three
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
namespace Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
private theorem neg_one_of_ne {x : ℤˣ} (h : x ≠ 1) : x = -1 := by
  rcases Int.units_eq_one_or x with hx | hx
  · exact absurd hx h
  · exact hx
private theorem no_three (R : Formalism.HC.Frame) {L : ℕ} (T : Finset ℕ) (hTr : ∀ s ∈ T, 4 * L * s < R.n0)
    (hTn : NoRel T L) (u0 : R.A) (hL : 3 ≤ L) (φ : R.GG) (hφ : φ ∉ R.Psi) (hφc : φ ≠ R.cc)
    (τ : R.GG) (hτ : τ ∈ R.Psi) (i : ℕ)
    (h0 : ∃ s ∈ T, Formalism.HC.Frame.placeOf (φ ^ i * τ) = R.tau2 (R.dig s + u0))
    (h1 : ∃ s ∈ T, Formalism.HC.Frame.placeOf (φ ^ (i + 1) * τ) = R.tau2 (R.dig s + u0))
    (h2 : ∃ s ∈ T, Formalism.HC.Frame.placeOf (φ ^ (i + 2) * τ) = R.tau2 (R.dig s + u0)) : False := by
  have key : ∀ (y : R.GG), (Formalism.HC.Frame.placeOf y).1.1 = -1 →
      (Formalism.HC.Frame.placeOf (φ * y)).1.1 = -1 → φ.1.1 = -1 := by
    intro y h0 h1
    have hφ2 : φ.1.2 = -1 := neg_one_of_ne hφ
    simp only [Formalism.HC.Frame.placeOf] at h0 h1
    rcases Int.units_eq_one_or y.1.2 with hy | hy
    · rw [if_pos hy] at h0
      have hm : (φ * y).1.2 = -1 := by
        simp [Prod.fst_mul, Prod.snd_mul, hφ2, hy]
      rw [if_neg (by rw [hm]; decide)] at h1
      simpa [Formalism.HC.Frame.cc, c0, Prod.fst_mul, Prod.snd_mul, h0] using h1
    · rw [if_neg (by rw [hy]; decide)] at h0
      have hm : (φ * y).1.2 = 1 := by
        simp [Prod.fst_mul, Prod.snd_mul, hφ2, hy]
      rw [if_pos hm] at h1
      have h0' : y.1.1 = 1 := by
        simpa [Formalism.HC.Frame.cc, c0, Prod.fst_mul, Prod.snd_mul] using h0
      simpa [Prod.fst_mul, h0'] using h1
  have hφ2 : φ.1.2 = -1 := neg_one_of_ne hφ
  obtain ⟨s1, hs1, e1⟩ := h0
  obtain ⟨s2, hs2, e2⟩ := h1
  obtain ⟨s3, hs3, e3⟩ := h2
  have hφ1 : φ.1.1 = -1 := key (φ ^ i * τ) (by rw [e1]; rfl)
    (by rw [← mul_assoc, ← pow_succ', e2]; rfl)
  have E : ∀ (k s : ℕ), Formalism.HC.Frame.placeOf (φ ^ k * τ) = R.tau2 (R.dig s + u0) →
      k • R.iotaInv φ.2 + R.iotaInv τ.2 = R.dig s + u0 := by
    intro k s hk
    have this : R.iotaInv (Formalism.HC.Frame.placeOf (φ ^ k * τ)).2 = R.iotaInv (R.tau2 (R.dig s + u0)).2 := by
      rw [hk]
    rw [Formalism.HC.Frame.placeOf_snd, Prod.snd_mul, Prod.pow_snd, Formalism.HC.Frame.iotaInv_mul,
      Formalism.HC.Frame.iotaInv_pow] at this
    change _ = R.iotaInv (R.iota _) at this
    rw [Formalism.HC.Frame.iotaInv_iota] at this
    exact this
  have E1 := E i s1 e1
  have E2 := E (i + 1) s2 e2
  have E3 := E (i + 2) s3 e3
  set x := R.iotaInv φ.2 with hxdef
  set T0 := R.iotaInv τ.2
  have hx1 : R.dig s2 - R.dig s1 = x := by
    have a : R.dig s2 = ((i + 1) • x + T0) - u0 := by rw [E2]; abel
    have b : R.dig s1 = (i • x + T0) - u0 := by rw [E1]; abel
    rw [a, b, succ_nsmul]
    abel
  have hx2 : R.dig s3 - R.dig s2 = x := by
    have a : R.dig s3 = ((i + 2) • x + T0) - u0 := by rw [E3]; abel
    have b : R.dig s2 = ((i + 1) • x + T0) - u0 := by rw [E2]; abel
    rw [a, b, show i + 2 = (i + 1) + 1 from rfl, succ_nsmul]
    abel
  have hx0 : x ≠ 0 := by
    intro h0
    apply hφc
    have h2 : φ.2 = 1 := (R.iotaInv_eq_zero_iff _).1 h0
    exact Prod.ext (Prod.ext hφ1 hφ2) h2
  have hzero : ((s1 : ℤ) + s3 - s2 - s2) • R.a0 = 0 := by
    rw [sub_zsmul, sub_zsmul, add_zsmul, natCast_zsmul, natCast_zsmul, natCast_zsmul]
    change R.dig s1 + R.dig s3 + -R.dig s2 + -R.dig s2 = 0
    have : R.dig s1 + R.dig s3 + -R.dig s2 + -R.dig s2 =
        (R.dig s3 - R.dig s2) - (R.dig s2 - R.dig s1) := by abel
    rw [this, hx1, hx2, sub_self]
  have hdvd : (R.n0 : ℤ) ∣ (s1 : ℤ) + s3 - s2 - s2 := addOrderOf_dvd_iff_zsmul_eq_zero.2 hzero
  have b1 := hTr s1 hs1
  have b2 := hTr s2 hs2
  have b3 := hTr s3 hs3
  have c1 : 12 * s1 ≤ 4 * L * s1 := Nat.mul_le_mul_right s1 (by omega)
  have c2 : 12 * s2 ≤ 4 * L * s2 := Nat.mul_le_mul_right s2 (by omega)
  have c3 : 12 * s3 ≤ 4 * L * s3 := Nat.mul_le_mul_right s3 (by omega)
  have habs : |(s1 : ℤ) + s3 - s2 - s2| < R.n0 := abs_lt.2 ⟨by omega, by omega⟩
  have hrel : (s1 : ℤ) + s3 - s2 - s2 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  have n12 : s1 ≠ s2 := by
    rintro rfl
    exact hx0 (by rw [← hx1, sub_self])
  have n23 : s2 ≠ s3 := by
    rintro rfl
    exact hx0 (by rw [← hx2, sub_self])
  have n13 : s1 ≠ s3 := by
    rintro rfl
    apply n12
    omega
  apply hTn s1 hs1 s2 hs2 s3 hs3 n12 n13 n23 1 2 (by norm_num) (by norm_num; omega) (by norm_num)
    (by norm_num; omega) (by norm_num)
  linarith
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) : TorusPairsWithVariant D := by
  intro hL φ hφ hφc τ hτ i ⟨h0, h1, h2⟩
  have mem : ∀ g : D.R.GG, g ∈ thick D → ∃ s ∈ D.host.T2, g = D.R.tau2 (D.R.dig s + D.host.u0) := by
    intro g hg
    obtain ⟨s, hs, he⟩ := Finset.mem_image.1 hg
    exact ⟨s, hs, he.symm⟩
  exact no_three D.R.toFrame D.host.T2 D.host.second_set_range D.host.second_set_no_relation D.host.u0 hL φ hφ hφc τ hτ i
    (mem _ h0) (mem _ h1) (mem _ h2)
end Formalism.MainNotions.UnusedSlot33
