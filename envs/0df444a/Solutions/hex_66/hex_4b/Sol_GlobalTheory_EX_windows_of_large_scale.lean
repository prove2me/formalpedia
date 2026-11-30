-- Prove2me | solution 1 for GlobalTheory.EX.windows_of_large_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:31:34.143857+00:00
-- url     : https://prove2.me/submissions/39acd735-84cc-4f58-bcdc-fbacca42402f

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparisonStatement
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScaleStatement
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_62.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowsOfExplicitParameters
import Theorems.hex_a9.hex_0f.Thm_GlobalTheory_EX_windows_scale_facts
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_EX_ten_ceil_logb_le_Lwv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_da.hex_16.Thm_Formalism_HC_Frame_natCard_A
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e1.hex_8b.Thm_GlobalTheory_T_explicitRanks_basic_bounds_large_scale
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
import Theorems.hex_cd.hex_58.Thm_UpperTheory_Mu_host_torsionOrder_le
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
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
namespace GlobalTheory.EX
private theorem torsionOrder_le_half_gap (eps ch : ℝ) (he : 0 < eps) (he' : eps < 1 / 52) (hch : 402 ≤ ch) :
    ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks) (H : Host R), s.eps = eps → x0 ≤ s.x → RankVal s R →
      (Units.torsionOrder H.E : ℝ) ≤ (h0v s ch : ℝ) / 2 := by
  obtain ⟨x2, h2⟩ := GlobalTheory.T.explicitRanks_basic_bounds_large_scale eps he he'
  refine ⟨max 8 x2, fun s R H hs hx hR => ?_⟩
  have hx8 : 8 ≤ s.x := le_trans (le_max_left _ _) hx
  have hx2 : x2 ≤ s.x := le_trans (le_max_right _ _) hx
  have hf : (R.f : ℝ) ≤ s.x ^ (3 : ℝ) := (h2 s R hs hx2 hR).1
  have hx0 : 0 < s.x := by linarith
  have hxo : 1 ≤ s.x := by linarith
  have hw : (Units.torsionOrder H.E : ℝ) ≤ 8 * (R.f : ℝ) ^ 2 := by
    exact_mod_cast UpperTheory.Mu.host_torsionOrder_le H
  have h7 : s.x ^ (7 : ℝ) = s.x * (s.x ^ (3 : ℝ)) ^ 2 := by
    rw [sq, ← Real.rpow_add hx0, show (7 : ℝ) = 1 + (3 + 3) by norm_num, Real.rpow_add hx0 1, Real.rpow_one]
  have h7c : s.x ^ (7 : ℝ) ≤ s.x ^ ch := Real.rpow_le_rpow_of_exponent_le hxo (by linarith)
  have hf2 : (R.f : ℝ) ^ 2 ≤ (s.x ^ (3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
  have h8 : 8 * (s.x ^ (3 : ℝ)) ^ 2 ≤ s.x * (s.x ^ (3 : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right hx8 (sq_nonneg _)
  have hc := Nat.le_ceil (s.x ^ ch)
  have e : (h0v s ch : ℝ) / 2 = (⌈s.x ^ ch⌉₊ : ℝ) := by
    unfold h0v
    push_cast
    ring
  rw [e]
  exact hw.trans ((mul_le_mul_of_nonneg_left hf2 (by norm_num)).trans
    (h8.trans (h7.symm.le.trans (h7c.trans hc))))
end GlobalTheory.EX
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution : ∀ eps cD ch C8 : ℝ, 0 < eps → eps < 1 / 52 → 0 ≤ cD → 402 ≤ ch → ∃ x0 : ℝ, ∀ (s : Scale) (D : D7) (bT : D.host.TT → ℤ), s.eps = eps → x0 ≤ s.x → RankVal s D.R → HostVal s C8 D.host → (∀ t, s.b' ≤ (bT t : ℝ) ∧ (bT t : ℝ) ≤ 2 * s.b') → HCVal s cD ch D.host (fun τ => (D.eTau τ : D.R.GG)) D.hc bT → let η : ℝ := (D.R.m : ℝ) * (h0v s ch : ℝ); let S : ℝ := (D.R.k : ℝ) * (4 * (Delv s cD : ℝ)); (∀ τ (t : D.host.TT) (hm : 0 < D.R.m), (D.eTau τ : D.R.GG) = D.R.tau1 t → (((D.hc τ).b ⟨0, hm⟩ : ℚ) : ℝ) - (bT t : ℝ) > ((D.R.k : ℝ) - 1) / 2 + 3) ∧ (∀ τ j, (((D.hc τ).b j : ℚ) : ℝ) ≤ s.b ^ 2) ∧ (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces → s.b ≤ wj D j τ ∧ wj D j τ ≤ s.b + η + 1) ∧ (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ (t : D.host.TT), (D.eTau τ : D.R.GG) = D.R.tau1 t → (bT t : ℝ) + s.b' / s.x ≤ wj D j τ ∧ wj D j τ ≤ (bT t : ℝ) + s.b' / s.x + η) ∧ (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, D.host.IsThin (D.eTau τ : D.R.GG) → s.w'' D.R.n ≤ wj D j τ ∧ wj D j τ ≤ s.w'' D.R.n + η) ∧ (∀ τ (h0 : 0 < D.R.k - 1), (D.eTau τ : D.R.GG) ∉ D.host.topPlaces → S ≤ (((D.hc τ).u ⟨0, by omega⟩ - (D.hc τ).v ⟨0, h0⟩ : ℚ) : ℝ) ∧ (((D.hc τ).u ⟨0, by omega⟩ - (D.hc τ).v ⟨0, h0⟩ : ℚ) : ℝ) ≤ 2 * S) ∧ (∀ τ (i : Fin (D.R.k - 1)), 0 ≤ (((D.hc τ).v i : ℚ) : ℝ) ∧ (((D.hc τ).v i : ℚ) : ℝ) ≤ S) ∧ (∀ τ (i j : Fin D.R.m), |(((D.hc τ).b i - (D.hc τ).e j : ℚ) : ℝ)| ≤ η) ∧ 1 ≤ (D.R.t : ℝ) ∧ (D.R.t : ℝ) ≤ s.x ^ (401 : ℝ) ∧ 10 * ⌈Real.logb 5 ((D.R.n : ℝ) * D.R.N D.R.m / D.R.m)⌉₊ + 20 ≤ D.host.Lw ∧ 0 < D.host.T2.card ∧ D.host.T2.card ≤ D.R.n := by
  intro eps cD ch C8 he he' hcD hch
  obtain ⟨x0, hx0⟩ := windows_scale_facts eps ch he he' hch
  obtain ⟨x1, hx1'⟩ := torsionOrder_le_half_gap eps ch he he' hch
  refine ⟨max x0 x1, fun s D bT hs hx hR hH hbT hC => ?_⟩
  obtain ⟨hk5, hη, hbb, hb6, ht, hnN⟩ := hx0 s D.R hs (le_trans (le_max_left _ _) hx) hR
  have htor := hx1' s D.R D.host hs (le_trans (le_max_right _ _) hx) hR
  obtain ⟨hv, hu, ⟨b1, hbe, htop, hthick, hthin⟩, -⟩ := hC
  obtain ⟨-, -, hT2, -, -, hLw, -, -⟩ := hH
  intro η S
  have hx1 := s.one_lt_alt
  have hxp : 0 < s.x := by linarith
  have hb'pos : 0 < s.b' := div_pos (mul_pos hxp (Real.exp_pos _)) (Real.exp_pos _)
  have hdiv : s.b' / s.x ≤ s.b' := div_le_self hb'pos.le hx1.le
  have hh2 : (2 : ℝ) ≤ (h0v s ch : ℝ) := by
    have : 1 ≤ ⌈s.x ^ ch⌉₊ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hxp _)
    exact_mod_cast (show 2 ≤ h0v s ch by unfold h0v; omega)
  have hD1 : (1 : ℝ) ≤ (Delv s cD : ℝ) := by
    have : 1 ≤ ⌈s.x ^ cD⌉₊ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hxp _)
    exact_mod_cast this
  have hbR : ∀ τ (j : Fin D.R.m), (((D.hc τ).b j : ℚ) : ℝ) = (b1 τ : ℝ) + (j.1 : ℝ) * (h0v s ch : ℝ) := by
    intro τ j; rw [(hbe τ j).1]; push_cast; rfl
  have heR : ∀ τ (j : Fin D.R.m), (((D.hc τ).e j : ℚ) : ℝ) =
      (b1 τ : ℝ) + (j.1 : ℝ) * (h0v s ch : ℝ) + (h0v s ch : ℝ) / 2 := by
    intro τ j; rw [(hbe τ j).2, (hbe τ j).1]; push_cast; rfl
  have hjη : ∀ j : Fin D.R.m, (j.1 : ℝ) * (h0v s ch : ℝ) + (h0v s ch : ℝ) ≤ η := by
    intro j
    have : (j.1 : ℝ) + 1 ≤ D.R.m := by exact_mod_cast j.2
    show _ ≤ (D.R.m : ℝ) * (h0v s ch : ℝ)
    nlinarith
  have hj0 : ∀ j : Fin D.R.m, 0 ≤ (j.1 : ℝ) * (h0v s ch : ℝ) := fun j => by positivity
  have hw : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, (b1 τ : ℝ) + 1 ≤ wj D j τ ∧
      wj D j τ ≤ (b1 τ : ℝ) + η - (h0v s ch : ℝ) / 2 := by
    intro j h1 h2 τ
    have hj : j - 1 < D.R.m := by omega
    unfold wj
    rw [dif_pos hj, heR]
    have a1 := hjη ⟨j - 1, hj⟩
    have a2 := hj0 ⟨j - 1, hj⟩
    constructor <;> linarith
  have htopR : ∀ τ (t : D.host.TT), (D.eTau τ : D.R.GG) = D.R.tau1 t →
      (bT t : ℝ) + s.b' / s.x - 1 < b1 τ ∧ (b1 τ : ℝ) ≤ (bT t : ℝ) + s.b' / s.x := by
    intro τ t h
    rw [htop τ t h]
    push_cast
    have a1 := Int.floor_le (s.b' / s.x)
    have a2 := Int.sub_one_lt_floor (s.b' / s.x)
    constructor <;> linarith
  have hthickR : ∀ τ, (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces →
      s.b ≤ b1 τ ∧ (b1 τ : ℝ) ≤ s.b + (h0v s ch : ℝ) / 2 := by
    intro τ h
    have a1 := Int.le_ceil s.b
    have a2 := Int.ceil_lt_add_one s.b
    obtain ⟨h1, h2⟩ := hthick τ h
    have a3 : ((⌈s.b⌉ : ℤ) : ℝ) ≤ b1 τ := by exact_mod_cast h1
    have a4 : (b1 τ : ℝ) + 1 ≤ ((⌈s.b⌉ : ℤ) : ℝ) + (Units.torsionOrder D.host.E : ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt h2
    constructor <;> linarith
  have hthinR : ∀ τ, D.host.IsThin (D.eTau τ : D.R.GG) →
      s.w'' D.R.n ≤ b1 τ ∧ (b1 τ : ℝ) ≤ s.w'' D.R.n + 1 := by
    intro τ h
    have a1 := Int.le_ceil (s.w'' D.R.n)
    have a2 := Int.ceil_lt_add_one (s.w'' D.R.n)
    rw [hthin τ h]
    constructor <;> linarith
  have hn1 : (1 : ℝ) ≤ D.R.n := by
    exact_mod_cast (show 1 ≤ D.R.n from D.R.ord_pos)
  have hk3 : 3 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hk3R : (3 : ℝ) ≤ D.R.k := by exact_mod_cast hk3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht, ?_, ?_, ?_⟩
  · intro τ t hm h
    rw [hbR]
    have := (htopR τ t h).1
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  · intro τ j
    have hb1 : (b1 τ : ℝ) ≤ 3 * s.b + 2 := by
      by_cases h1 : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
      · unfold Host.topPlaces at h1
        obtain ⟨t, ht1, ht2⟩ := Finset.mem_image.1 h1
        have a1 := (htopR τ ⟨t, ht1⟩ ht2.symm).2
        have a2 := (hbT ⟨t, ht1⟩).2
        linarith
      · by_cases h2 : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
        · have := (hthickR τ h2).2
          have a1 := hjη j
          have a2 := hj0 j
          have a3 : η ≤ s.b := hη
          linarith
        · have a1 := (hthinR τ ⟨(D.eTau τ).2, h1, h2⟩).2
          have a2 : s.w'' D.R.n ≤ s.b' := div_le_self hb'pos.le (by nlinarith)
          linarith
    rw [hbR]
    have a1 := hjη j
    have a2 : η ≤ s.b := hη
    nlinarith
  · intro j h1 h2 τ h
    have a1 := hw j h1 h2 τ
    have a2 := hthickR τ h
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro j h1 h2 τ t h
    have a1 := hw j h1 h2 τ
    have a2 := htopR τ t h
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro j h1 h2 τ h
    have a1 := hw j h1 h2 τ
    have a2 := hthinR τ h
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro τ h0 h
    have e1 : (((D.hc τ).u ⟨0, by omega⟩ - (D.hc τ).v ⟨0, h0⟩ : ℚ) : ℝ) = S + 1 / 2 := by
      rw [(hu τ (by omega) h).1, hv τ ⟨0, h0⟩]
      simp only [Nat.sub_zero, S]
      push_cast
      ring
    have hS : 1 ≤ S := by
      show 1 ≤ (D.R.k : ℝ) * (4 * (Delv s cD : ℝ))
      nlinarith
    rw [e1]
    constructor <;> linarith
  · intro τ i
    rw [hv τ i]
    have a1 : ((D.R.k - 2 - i.1 : ℕ) : ℝ) ≤ D.R.k := by
      exact_mod_cast (by omega : D.R.k - 2 - i.1 ≤ D.R.k)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right a1 (by positivity)⟩
  · intro τ i j
    rw [Rat.cast_sub, hbR, heR, abs_le]
    have a1 := hjη i
    have a2 := hjη j
    have a3 := hj0 i
    have a4 := hj0 j
    constructor <;> linarith
  · have := D.R.rank_add_five_le
    exact_mod_cast (by omega : 1 ≤ D.R.t)
  · rw [hLw]
    exact ten_ceil_logb_le_Lwv s _ (by positivity) hnN
  · have a1 : 0 < s.x ^ (-s.eps) * (D.R.n : ℝ) := mul_pos (Real.rpow_pos_of_pos hxp _) (by linarith)
    exact_mod_cast lt_of_lt_of_le a1 hT2
  · have hsub : D.host.T2 ⊆ Finset.range D.R.n := by
      intro a ha
      have a1 := D.host.second_set_range a ha
      have a2 := D.host.two_le_Lw
      rw [Finset.mem_range]
      have a3 : D.R.n0 ≤ D.R.n :=
        addOrderOf_le_card.trans (le_of_eq D.R.toFrame.natCard_A)
      nlinarith
    simpa using Finset.card_le_card hsub
end GlobalTheory.EX
