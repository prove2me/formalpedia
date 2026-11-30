-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.c_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:02:07.38077+00:00
-- url     : https://prove2.me/submissions/e81b3762-ac6d-41f9-8bde-b780ca83f690

import Definitions.hex_34.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SortGetDSpec
import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Theorems.hex_3c.hex_35.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_six_le_Ns
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
section Num61
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
private theorem fr_lt_fr_of_lt {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) :
    ∀ i i', i < i' → i' < r → F.fr j i < F.fr j i' := by
  intro i i' hii' hi'
  induction i' with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hii' with h | h
    · exact (ih h (by omega)).trans (hV.2.2.1 j k hi')
    · subst h
      exact hV.2.2.1 j i hi'
private theorem fr_le_fr_of_le {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) (i : ℕ)
    (hi : i < r) : F.fr j 0 ≤ F.fr j i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · rw [h]
  · exact (fr_lt_fr_of_lt hV j 0 i h hi).le
end Num61
end Formalism.MainNotions.SelectionLemmas.Pf.TE
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hX : X.Hyp p K) (h41 : ∀ t ∈ X.F.TT, (9 / 10 : ℝ) * (X.deg t : ℝ) ≤ (X.a' p K t : ℝ))
    (j y : ℤ) (hy : y ∈ X.F.letters j) :
    (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ (X.F.dist j y + X.Rj p K j) ≤
        (X.a' p K (posOf n' y) : ℝ) ∧
      (9 / 10 : ℝ) * X.a ≤ (X.a' p K (posOf n' y) : ℝ) ∧ (X.a' p K (posOf n' y) : ℝ) ≤ 2 * X.a := by
  have hV := hX.valid
  have hr2 := hX.r2
  have hp1 : (1 : ℝ) ≤ p := by have := hX.p13; exact_mod_cast (by omega : 1 ≤ p)
  have hyL := hy
  simp only [Frames.letters, Finset.mem_filter, Finset.mem_Icc] at hy
  obtain ⟨⟨hy1, hy2⟩, hyT⟩ := hy
  have hdeg := hX.degs _ hyT
  have h41y := h41 _ hyT
  have ha'le : (X.a' p K (posOf n' y) : ℝ) ≤ X.deg (posOf n' y) := by
    have h0 : X.a' p K (posOf n' y) ≤ X.deg (posOf n' y) := by
      unfold Dat.a' Dat.d
      rw [if_pos hyT]
      omega
    exact_mod_cast h0
  refine ⟨?_, by linarith [hdeg.1], by linarith [hdeg.2]⟩
  have hwL : X.F.fr (j - 1) 0 ∈ X.F.letters j := by
    simp only [Frames.letters, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_refl _, ?_⟩, (hV.2.2.2.2.1 (j - 1) 0 (by omega)).1⟩
    have hg := hV.2.2.2.1 (j - 1)
    rw [sub_add_cancel] at hg
    have h1 := fr_le_fr_of_le hV (j - 1) (r - 1) (by omega)
    have h2 := fr_le_fr_of_le hV j (r - 1) (by omega)
    omega
  have hdist : X.F.dist j y ≤ X.F.dist j (X.F.fr (j - 1) 0) := by
    unfold Frames.dist
    exact Int.toNat_le_toNat (by omega)
  have hQ0 : (p : ℝ) ^ X.F.dist j (X.F.fr (j - 1) 0) ≤ X.Q := hX.twist j _ hwL
  have hQ1 : 1 ≤ X.Q := (one_le_pow₀ hp1).trans hQ0
  have hY := hX.Y1
  have hNs : (6 : ℝ) ≤ X.Ns := by exact_mod_cast six_le_Ns hX
  have hk1 : (1 : ℝ) ≤ ((r + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + K)
  have hE : (1 : ℝ) ≤ (X.E₀ : ℝ) + X.mStar + 1 := by
    have h1 : (0 : ℝ) ≤ X.E₀ := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ X.mStar := Nat.cast_nonneg _
    linarith
  have hkdef : Dat.k (r := r) K = ((r + K : ℕ) : ℝ) := rfl
  set D0 := X.F.dist j (X.F.fr (j - 1) 0) with hD0
  set Dn := 8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ D0 with hDnd
  have hYk : 0 ≤ X.Y * ((r + K : ℕ) : ℝ) ^ 2 * X.Ns :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hDn : 0 < Dn := by
    rw [hDnd, hkdef]
    have h1 : (0 : ℝ) < (p : ℝ) ^ D0 := pow_pos (by linarith) _
    have h2 : (0 : ℝ) < X.Y * ((r + K : ℕ) : ℝ) ^ 2 * X.Ns := by
      have h3 : (0 : ℝ) < ((r + K : ℕ) : ℝ) ^ 2 := by positivity
      have h4 : (0 : ℝ) < X.Ns := by linarith
      have h5 : (0 : ℝ) < X.Y := by linarith
      positivity
    nlinarith
  have hDa : Dn ≤ X.a := by
    have h1 : (8 : ℝ) ≤ 32 * p := by linarith
    have h2 : (p : ℝ) ^ D0 ≤ X.Q ^ 2 * ((X.E₀ : ℝ) + X.mStar + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hE (sq_nonneg X.Q)]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by linarith)) hYk
    calc Dn = 8 * (p : ℝ) ^ D0 * (X.Y * ((r + K : ℕ) : ℝ) ^ 2 * X.Ns) := by rw [hDnd, hkdef]; ring
      _ ≤ 32 * p * (X.Q ^ 2 * ((X.E₀ : ℝ) + X.mStar + 1)) * (X.Y * ((r + K : ℕ) : ℝ) ^ 2 * X.Ns) := h3
      _ = 32 * (p : ℝ) * X.Y * ((r + K : ℕ) : ℝ) ^ 2 * (X.Ns : ℝ) * X.Q ^ 2 *
          ((X.E₀ : ℝ) + X.mStar + 1) := by ring
      _ ≤ X.a := hX.P3
  have hfl1 : ⌊X.a / Dn⌋₊ ≠ 0 := by
    have h1 : 1 ≤ ⌊X.a / Dn⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hDn]; linarith)
    omega
  have hRjdef : X.Rj p K j = Nat.log p ⌊X.a / Dn⌋₊ := rfl
  have hRj : (p : ℝ) ^ (X.Rj p K j) ≤ X.a / Dn := by
    have h1 : p ^ (X.Rj p K j) ≤ ⌊X.a / Dn⌋₊ := by rw [hRjdef]; exact Nat.pow_log_le_self p hfl1
    calc (p : ℝ) ^ (X.Rj p K j) = ((p ^ X.Rj p K j : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊X.a / Dn⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ X.a / Dn := Nat.floor_le (div_nonneg (by linarith) hDn.le)
  have hpd : (p : ℝ) ^ (X.F.dist j y) ≤ (p : ℝ) ^ D0 := pow_le_pow_right₀ hp1 hdist
  have hA : 0 ≤ (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) := by
    rw [hkdef]
    have := hYk
    nlinarith
  have e : (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ (X.F.dist j y + X.Rj p K j) ≤
      (9 / 10) * X.a := by
    rw [pow_add]
    calc (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * ((p : ℝ) ^ X.F.dist j y * (p : ℝ) ^ X.Rj p K j)
        ≤ (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * ((p : ℝ) ^ D0 * (X.a / Dn)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpd hRj (by positivity) (by positivity)) hA
      _ = (9 / 10) * X.a := by
          have hk0 : Dat.k (r := r) K ≠ 0 := by rw [hkdef]; linarith
          have hY0 : X.Y ≠ 0 := by linarith
          have hN0 : (X.Ns : ℝ) ≠ 0 := by linarith
          have hpD : (p : ℝ) ^ D0 ≠ 0 := pow_ne_zero _ (by linarith)
          rw [hDnd]
          field_simp
          ring
  linarith [hdeg.1, h41y]
end Formalism.MainNotions.SelectionLemmas.Pf.TE
