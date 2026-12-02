-- Prove2me | solution 1 for GlobalTheory.ZetaDenominator.zetaBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:31:08.549371+00:00
-- url     : https://prove2.me/submissions/e25cbc5f-64ea-482d-b7a1-8ce174bded0f

import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleSignatures
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumericalConditionsTheoremTLargePrimeStatement
import Definitions.hex_1e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmodStatement
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBoundStatement
import Definitions.hex_44.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulPhiMemLatticeOfMemFiltrationStatement
import Definitions.hex_d9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLpowEisensteinPowTwistedDecompStatement
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaMemPowInvPhiModuleLattice
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_64.hex_35.Thm_GlobalTheory_BK_E_pow_mul_Ezpow_neg
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_BK_PhiMod_EN_apply
import Theorems.hex_98.hex_c8.Thm_GlobalTheory_BK_PhiMod_Mon_apply
import Theorems.hex_22.hex_14.Thm_GlobalTheory_BK_PhiMod_cls_eq_zero_iff
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_a6.hex_27.Thm_GlobalTheory_BK_PhiMod_lphi_apply
import Theorems.hex_f2.hex_2b.Thm_GlobalTheory_BK_PhiMod_mem_M_of_mem_Man
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_90.hex_e0.Thm_GlobalTheory_BK_PhiMod_phi_smul
import Theorems.hex_ba.hex_b1.Thm_GlobalTheory_BK_PhiMod_zeta_eq
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_43.hex_75.Thm_GlobalTheory_BK_exists_mul_frob_E
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_98.hex_68.Thm_GlobalTheory_BK_mem_divE
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_T_breuilKisin_lpow_eisensteinPow_twisted_decomp
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_T_maxFrobeniusOrbitLengthDiff_bounds_zmod
import Theorems.hex_81.hex_44.Thm_GlobalTheory_T_numerical_conditions_theorem_T_large_prime
import Theorems.hex_6b.hex_bc.Thm_GlobalTheory_T_prime_pow_smul_descent_phi_mem_lattice_of_orbit_bound
import Theorems.hex_47.hex_72.Thm_GlobalTheory_T_prime_pow_smul_phi_mem_lattice_of_mem_filtration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.ZetaDenominator
namespace GlobalTheory.ZetaDenominator
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleSignatures.ZetaBound := by
  intro O K _ _ _ _ _ l e a ι _ _ _ _ _ _ _ N η H Sig U hA D hT y' hy' m hm hMon
  haveI : CompleteSpace K := by
    haveI := TameDescentExponentData.finite (K := K) (l := l) (e := e) (a := a)
    exact FiniteDimensional.complete ℚ_[l] K
  have hl : l.Prime := Fact.out
  have ha : 1 ≤ a := NeZero.one_le
  obtain ⟨hr1, hrN, hrper⟩ := GlobalTheory.T.maxFrobeniusOrbitLengthDiff_bounds_zmod l e a hl ha (TameDescentExponentData.succ_eq (K := K)) Sig N
    hA.frob_mem hA.zero_mem_Sig hA.card_Sig hA.two_le
  obtain ⟨-, n2, n3, -, -, n6⟩ := GlobalTheory.T.numerical_conditions_theorem_T_large_prime l H N η (maxPeriod l Sig) hA.two_le hA.one_le hA.lt hrN hA.large
  have hl2 : l ≠ 2 := by have := hA.lt; have := hA.one_le; omega
  have hφm := GlobalTheory.T.prime_pow_smul_descent_phi_mem_lattice_of_orbit_bound O K l e a ι η H D (maxPeriod l Sig) hr1
    (fun τ c hc => hrper c (hT.chars_subset τ hc)) n6 hl2 m hm
  obtain ⟨P0, hP0, F0, hF0, hQF, hdec⟩ := GlobalTheory.T.breuilKisin_lpow_eisensteinPow_twisted_decomp O K l e a ι η H D (η * (maxPeriod l Sig + 1)) hA.one_le hA.lt
    (by have := hA.one_le; omega) (by omega) y' hy' m hm hφm
  show (l : K) ^ (η * (maxPeriod l Sig + 1)) • D.zeta (y' + D.phi m) ∈ D.MM
  set c₁ := η * (maxPeriod l Sig + 1)
  set y := y' + D.phi m
  set w := E K l e • D.zeta y - D.EN y with hw_def
  have hw : w ∈ D.Man := by
    have h : D.EN y - E K l e • D.zeta y ∈ D.Man := (D.cls_eq_zero_iff).1 (by rw [← PhiMod.Mon_apply]; exact hMon)
    have := D.Man.neg_mem h
    rwa [neg_sub] at this
  obtain ⟨c, hc, hcE⟩ := exists_mul_frob_E (O := O) (K := K) l e
  have hζ : D.zeta y = c • D.phi w := by
    have h1 : w = E K l e • (D.zeta y - D.conn y) := by simp only [hw_def, PhiMod.EN_apply, smul_sub]
    rw [h1, PhiMod.phi_smul, smul_smul, hcE]
    conv_lhs => rw [PhiMod.zeta_eq, PhiMod.lphi_apply]
    simp only [Nat.cast_smul_eq_nsmul]
  have hE1 : E K l e ^ (2 * H) * Ezpow K l e (-(2 * H : ℤ)) = 1 := by
    have := E_pow_mul_Ezpow_neg (K := K) l e (2 * H)
    push_cast at this
    exact this
  set Q := Ezpow K l e (-(2 * H : ℤ)) • (((l : K) ^ (3 * H))⁻¹ • F0) with hQ_def
  set X0 := Ezpow K l e (-(2 * H : ℤ)) • P0 with hX0_def
  have hsplit : (l : K) ^ c₁ • w = X0 + Q := by
    have h : (l : K) ^ c₁ • w = Ezpow K l e (-(2 * H : ℤ)) • (E K l e ^ (2 * H) • ((l : K) ^ c₁ • w)) := by
      rw [smul_smul, mul_comm, hE1, one_smul]
    rw [h, smul_comm (E K l e ^ (2 * H)) ((l : K) ^ c₁) w, hdec, smul_add]
  have hQ : Q ∈ D.Man := by
    rw [hQ_def, smul_comm]
    exact D.Man.smul_mem _ hQF
  have hX0 : X0 ∈ D.Man := by
    have : X0 = (l : K) ^ c₁ • w - Q := by rw [hsplit, add_sub_cancel_right]
    rw [this]
    exact D.Man.sub_mem (D.Man.smul_mem _ hw) hQ
  have hX0E : X0 ∈ D.EM (2 * H + η) := by
    rw [mem_divE, hX0_def, smul_smul, pow_add, mul_right_comm, hE1, one_mul]
    exact D.upper _ hP0
  have hX0M : X0 ∈ D.M := PhiMod.mem_M_of_mem_Man _ hX0E hX0
  have hφX0 : D.phi X0 ∈ D.MM := PhiMod.ext_mono _ (A_le_S l e) (D.phi_mem_L hX0M)
  obtain ⟨v', hv', hv'eq⟩ := GlobalTheory.T.prime_pow_smul_phi_mem_lattice_of_mem_filtration O K l e a ι η H D (10 * H) (by omega) F0 hF0
  have hl0 : (l : K) ≠ 0 := l_ne_zero (K := K) l
  have hF : D.phi F0 = (l : K) ^ (3 * H) • ((l : K) ^ (2 * H) • ((l : K) ^ (5 * H - η) • v')) := by
    apply smul_right_injective _ (pow_ne_zero η hl0)
    rw [show 10 * H = η + (3 * H + (2 * H + (5 * H - η))) by have := hA.lt; omega] at hv'eq
    simpa only [pow_add, mul_smul] using hv'eq
  have hfr : (l : K⟦X⟧) ^ (2 * H) * frob K l (Ezpow K l e (-(2 * H : ℤ))) = c ^ (2 * H) := by
    rw [← hcE, mul_pow, ← map_pow, mul_assoc, ← map_mul, hE1, map_one, mul_one]
  have hcast : ∀ (n : ℕ) (x : Vec K a ι), (l : K) ^ n • x = (l : K⟦X⟧) ^ n • x := by
    intro n x
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hφQ' : D.phi Q = c ^ (2 * H) • ((l : K) ^ (5 * H - η) • v') := by
    rw [hQ_def, PhiMod.phi_smul, map_smul, hF, inv_smul_smul₀ (pow_ne_zero _ hl0), hcast (2 * H), smul_smul, mul_comm (frob K l _), hfr]
  have hφQ : D.phi Q ∈ D.MM := by
    rw [hφQ']
    refine D.MM.smul_mem ⟨c ^ (2 * H), pow_mem hc _⟩ ?_
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hv' _
  have key : (l : K) ^ c₁ • D.zeta y = c • (D.phi X0 + D.phi Q) := by
    rw [← map_add, ← hsplit, map_smul, hζ, smul_comm]
  rw [key]
  exact D.MM.smul_mem ⟨c, hc⟩ (add_mem hφX0 hφQ)
end GlobalTheory.ZetaDenominator
