-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.carrier_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:09:16.164886+00:00
-- url     : https://prove2.me/submissions/cd0e3d3d-16fe-4f6e-b067-4a69b1bca1b4

import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
import Theorems.hex_ba.hex_1f.Thm_Nikodym_LowerBound_pow_mul_le_of_mul_le
import Theorems.hex_b5.hex_36.Thm_Nikodym_LowerBound_carrier_step_arith
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le
import Theorems.hex_cb.hex_58.Thm_Nikodym_LowerBound_PrivateFamily_card_le_degree_mul_pow
import Theorems.hex_9f.hex_57.Thm_Nikodym_LowerBound_PrivateFamily_card_le_degree_of_quotDim_le_one
import Theorems.hex_7d.hex_e0.Thm_Nikodym_LowerBound_PrivateFamily_comap_b
import Theorems.hex_55.hex_2c.Thm_Nikodym_LowerBound_PrivateFamily_comap_v
import Theorems.hex_56.hex_d0.Thm_Nikodym_LowerBound_PrivateFamily_exists_component_family
import Theorems.hex_88.hex_f1.Thm_Nikodym_LowerBound_PrivateFamily_exists_cut_of_card_pos
import Theorems.hex_39.hex_f7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_b
import Theorems.hex_65.hex_b4.Thm_Nikodym_LowerBound_PrivateFamily_restrict_lineIdeal
import Theorems.hex_24.hex_b7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_v
import Theorems.hex_c4.hex_6c.Thm_Nikodym_LowerBound_gridJetsLinearMap_mk
import Theorems.hex_08.hex_2d.Thm_Nikodym_LowerBound_jetsLinearMap_apply
import Theorems.hex_71.hex_a7.Thm_Nikodym_LowerBound_le_mul_add
import Theorems.hex_64.hex_57.Thm_Nikodym_LowerBound_le_r
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_b3.hex_28.Thm_Nikodym_LowerBound_lt_mul
import Theorems.hex_fc.hex_51.Thm_Nikodym_LowerBound_mul_le
import Theorems.hex_84.hex_0e.Thm_Nikodym_LowerBound_omittedJetsLinearMap_apply
import Theorems.hex_11.hex_fd.Thm_Nikodym_LowerBound_r_le_of_le
attribute [local simp] Nikodym.LowerBound.PrivateFamily.comap_b
attribute [local simp] Nikodym.LowerBound.PrivateFamily.comap_v
attribute [local simp] Nikodym.LowerBound.PrivateFamily.restrict_b
attribute [local simp] Nikodym.LowerBound.PrivateFamily.restrict_lineIdeal
attribute [local simp] Nikodym.LowerBound.PrivateFamily.restrict_v
attribute [local simp] Nikodym.LowerBound.gridJetsLinearMap_mk
attribute [local simp] Nikodym.LowerBound.jetsLinearMap_apply
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.omittedJetsLinearMap_apply



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
universe u
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
namespace PrivateFamily
theorem _root_.solution (H : AlgebraInterface K d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ {E : Type u} [Fintype E] (P : PrivateFamily F d E) {I : Ideal (MvPolynomial (Fin d) K)},
      I.IsPrime → quotDim I = k → (∀ e, I ≤ P.lineIdeal (K := K) e) →
      Fintype.card E ^ 2 ^ (k - 1) * Fintype.card F ≤
        ((8 * d ^ 2 + 1) * degree I) ^ 2 ^ (k - 1) * Fintype.card F ^ (k * 2 ^ (k - 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- the curve case C08: `L ≤ Δ ≤ C Δ`
    intro E _ P I hI hdim hIP
    haveI := hI
    simp only [Nat.sub_self, pow_zero, pow_one, one_mul]
    refine Nat.mul_le_mul_right _ ((P.card_le_degree_of_quotDim_le_one hdim.le hIP).trans ?_)
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  | succ k hk ih =>
    intro E _ P I hI hdim hIP
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j]
    set q := Fintype.card F
    set L := Fintype.card E
    set Δ := degree I
    set n := 2 ^ j
    have hn : 0 < n := by positivity
    -- the trivial case `L = 0`
    rcases Nat.eq_zero_or_pos L with hL0 | hL
    · rw [hL0, zero_pow (by omega), zero_mul]
      exact Nat.zero_le _
    -- point counting C01: `L ≤ M = Δ q ^ (k + 1)`
    have hLM : L ≤ Δ * q ^ (j + 1 + 1) := by
      have h := P.card_le_degree_mul_pow H hI hIP
      rwa [hdim] at h
    have hM : 0 < Δ * q ^ (j + 1 + 1) := hL.trans_le hLM
    rcases lt_or_ge (q * L) ((8 * d ^ 2 + 1) * (Δ * q ^ (j + 1 + 1))) with hsmall | hbig
    · -- small case: raise `q L ≤ C M` to the power `2 n`
      calc L ^ (n * 2) * q ≤ ((8 * d ^ 2 + 1) * (Δ * q ^ (j + 1 + 1))) ^ (n * 2) :=
            pow_mul_le_of_mul_le (by omega) hsmall.le
        _ = ((8 * d ^ 2 + 1) * Δ) ^ (n * 2) * q ^ ((j + 1 + 1) * (n * 2)) := by
            simp only [mul_pow, ← pow_mul]
            ring
    · -- multiplicity choice C05
      have har : 8 * d ^ 2 ≤ 8 * d ^ 2 * (Δ * q ^ (j + 1 + 1)) / L + 1 :=
        le_r _ _ _ hL hLM
      have hrq : 8 * d ^ 2 * (Δ * q ^ (j + 1 + 1)) / L + 1 ≤ q :=
        r_le_of_le _ _ _ _ hL hM hbig
      have hlt : 8 * d ^ 2 * (Δ * q ^ (j + 1 + 1)) <
          (8 * d ^ 2 * (Δ * q ^ (j + 1 + 1)) / L + 1) * L :=
        lt_mul _ _ _ hL
      have hrL : (8 * d ^ 2 * (Δ * q ^ (j + 1 + 1)) / L + 1) * L ≤
          (8 * d ^ 2 + 1) * (Δ * q ^ (j + 1 + 1)) :=
        (mul_le _ _ _).trans (le_mul_add _ _ _ hLM)
      -- interpolation cut C04
      obtain ⟨g, hgI, hgT, hg, -⟩ :=
        P.exists_cut_of_card_pos H hI hd (by omega) hIP hL har hrq (by rw [hdim]; exact hlt)
      -- component assignment and selection C06 + C07
      haveI : Nonempty E := Fintype.card_pos_iff.mp hL
      obtain ⟨J, s, hJ, hJdim, hJdeg, -, hJle, hcard⟩ :=
        P.exists_component_family H hI (by omega) hIP hgI hgT hg
      have hJk : quotDim J = j + 1 := by omega
      -- inductive hypothesis on the subfamily carried by `J`
      have ih' := ih (P.restrict s) hJ hJk hJle
      rw [Fintype.card_coe] at ih'
      have hT : (8 * d ^ 2 * (Δ * q ^ (j + 1 + 1)) / L + 1) * (q - 1) - 1 ≤
          (8 * d ^ 2 * (Δ * q ^ (j + 1 + 1)) / L + 1) * q :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact carrier_step_arith hJdeg ih' hcard hT hrL
end PrivateFamily
end Nikodym.LowerBound
