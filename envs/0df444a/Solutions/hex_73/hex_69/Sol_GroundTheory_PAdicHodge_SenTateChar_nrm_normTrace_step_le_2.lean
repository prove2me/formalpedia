-- Prove2me | solution 2 for GroundTheory.PAdicHodge.SenTateChar.nrm_normTrace_step_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:22:30.249246+00:00
-- url     : https://prove2.me/submissions/07c4cdcd-495a-40ba-b1ff-fd12e276392d

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Theorems.hex_6d.hex_77.Thm_GroundTheory_PAdicHodge_SenTateChar_baseUnifNrm_le_one
import Theorems.hex_9a.hex_87.Thm_GroundTheory_PAdicHodge_SenTateChar_div_mul_geom_sum_mul_sub_one
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_07.hex_05.Thm_GroundTheory_PAdicHodge_SenTateChar_charTower_mono
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_mul_inv_pow_mem
import Theorems.hex_98.hex_56.Thm_GroundTheory_PAdicHodge_SenTateChar_finiteDimensional_charTower
import Theorems.hex_c1.hex_e0.Thm_GroundTheory_PAdicHodge_SenTateChar_fixingSubgroup_charTower
import Theorems.hex_9e.hex_b7.Thm_GroundTheory_PAdicHodge_SenTateChar_map_mem_charTower
import Theorems.hex_66.hex_04.Thm_GroundTheory_PAdicHodge_SenTateChar_mem_charTowerGal
import Theorems.hex_cb.hex_92.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_natCast_prime_eq
import Theorems.hex_ac.hex_74.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_normTrace_mul_le
import Theorems.hex_c8.hex_b8.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_sub_le_of_mem_unitsOneAdd
import Theorems.hex_7f.hex_df.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_prime_mem_iff
import Theorems.hex_aa.hex_5e.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_prime_pow_mem_not_mem
import Theorems.hex_9d.hex_1c.Thm_GroundTheory_PAdicHodge_baseUnifNrm_pos
import Theorems.hex_89.hex_44.Thm_GroundTheory_PAdicHodge_nrm_nonneg
import Theorems.hex_49.hex_56.Thm_GroundTheory_PAdicHodge_nrm_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) (hA : ∀ n, artinImage K η n ≠ ⊥)
    {n' n₀ : ℕ} (hn' : n' ≤ n₀) (h2 : 2 ≤ artinLevel K η n')
    (hper : ∀ n, n₀ ≤ n →
      artinLevel K η (n + absRamificationIndex K) = artinLevel K η n + 1)
    {τ : Gal(PadicAlgCl p/K)} {b : ℕ} (hb2 : 2 ≤ b) (hτb : η τ ∈ unitsOneAdd p b)
    (hτb' : η τ ∉ unitsOneAdd p (b + 1)) {k : ℕ} (hkb : b ≤ k) (hk : artinLevel K η n₀ ≤ k)
    {y : PadicAlgCl p} (hy : y ∈ charTower η (k + 1)) :
    nrm K (normTrace (charTower η k) y) ≤ baseUnifNrm K (PadicAlgCl p) ^
      (-((absRamificationIndex K : ℝ) * (p : ℝ) ^ (-((k - artinLevel K η n₀ : ℕ) : ℤ)))) *
        nrm K y := by
  have : FiniteDimensional K (charTower η (k + 1)) := finiteDimensional_charTower hη (k + 1)
  obtain ⟨hτk, hτk'⟩ := pow_prime_pow_mem_not_mem hb2 hτb hτb' (k - b)
  rw [Nat.add_sub_cancel' hkb] at hτk hτk'
  have hk2 : 2 ≤ k := hb2.trans hkb
  have hητk : η (τ ^ p ^ (k - b)) = η τ ^ p ^ (k - b) := map_pow _ _ _
  have hτM : τ ^ p ^ (k - b) ∈ (charTower η k).fixingSubgroup := by
    rw [fixingSubgroup_charTower hη, mem_charTowerGal, hητk]; exact hτk
  have hτp : (τ ^ p ^ (k - b)) ^ p ∈ (charTower η (k + 1)).fixingSubgroup := by
    rw [fixingSubgroup_charTower hη, mem_charTowerGal, map_pow, hητk]
    exact (pow_prime_mem_iff hk2 hτk).1
  have hτ1 : τ ^ p ^ (k - b) ∉ (charTower η (k + 1)).fixingSubgroup := by
    rw [fixingSubgroup_charTower hη, mem_charTowerGal, hητk]; exact hτk'
  have hgen : ∀ σ ∈ (charTower η k).fixingSubgroup, ∃ j : ℕ,
      ∀ z ∈ charTower η (k + 1), σ z = ((τ ^ p ^ (k - b)) ^ j) z := by
    intro σ hσ
    rw [fixingSubgroup_charTower hη, mem_charTowerGal] at hσ
    obtain ⟨j, hj⟩ := exists_mul_inv_pow_mem hk2 hτk hτk' hσ (k + 1)
    refine ⟨j, fun z hz => ?_⟩
    have hmem : ((τ ^ p ^ (k - b)) ^ j)⁻¹ * σ ∈ (charTower η (k + 1)).fixingSubgroup := by
      rw [fixingSubgroup_charTower hη, mem_charTowerGal, map_mul, map_inv, map_pow, hητk,
        mul_comm]
      exact hj
    have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem z hz
    calc σ z = ((τ ^ p ^ (k - b)) ^ j * (((τ ^ p ^ (k - b)) ^ j)⁻¹ * σ)) z := by
          rw [mul_inv_cancel_left]
      _ = ((τ ^ p ^ (k - b)) ^ j) ((((τ ^ p ^ (k - b)) ^ j)⁻¹ * σ) z) := rfl
      _ = ((τ ^ p ^ (k - b)) ^ j) z := by rw [hfix]
  have hτM' : ∀ z ∈ charTower η (k + 1), (τ ^ p ^ (k - b)) z ∈ charTower η (k + 1) :=
    fun z hz => map_mem_charTower hη _ hz

  have hϖ0 : 0 < baseUnifNrm K (PadicAlgCl p) := baseUnifNrm_pos
  have hϖ1 : baseUnifNrm K (PadicAlgCl p) ≤ 1 := baseUnifNrm_le_one
  set X : ℝ := (absRamificationIndex K : ℝ) / p *
    ∑ i ∈ Finset.range (k - artinLevel K η n₀), (p : ℝ) ^ (-(i : ℤ)) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hρ0 : 0 ≤ baseUnifNrm K (PadicAlgCl p) ^ X := Real.rpow_nonneg hϖ0.le X
  have hρ1 : baseUnifNrm K (PadicAlgCl p) ^ X ≤ 1 := Real.rpow_le_one hϖ0.le hϖ1 hX0
  have hρ : ∀ z ∈ charTower η (k + 1),
      nrm K ((τ ^ p ^ (k - b)) z - z) ≤ baseUnifNrm K (PadicAlgCl p) ^ X * nrm K z :=
    fun z hz => nrm_sub_le_of_mem_unitsOneAdd hη hA hn' h2 hper hk (by rw [hητk]; exact hτk) hz
  have h := nrm_normTrace_mul_le (M := charTower η k) (M' := charTower η (k + 1))
    (hMM' := charTower_mono η (Nat.le_succ k)) (hτM := hτM) (hτp := hτp) (hτ1 := hτ1)
    (hgen := hgen) (hτM' := hτM') (hρ0 := hρ0) (hρ1 := hρ1) (hρ := hρ) (hy := hy)

  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hpe : nrm K (p : PadicAlgCl p) =
      baseUnifNrm K (PadicAlgCl p) ^ (absRamificationIndex K : ℝ) := by
    rw [nrm_natCast_prime_eq p, Real.rpow_natCast]
  have hρp : (baseUnifNrm K (PadicAlgCl p) ^ X) ^ (p - 1) =
      baseUnifNrm K (PadicAlgCl p) ^ (absRamificationIndex K : ℝ) *
        baseUnifNrm K (PadicAlgCl p) ^ (-((absRamificationIndex K : ℝ) *
          (p : ℝ) ^ (-((k - artinLevel K η n₀ : ℕ) : ℤ)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hϖ0.le, ← Real.rpow_add hϖ0]
    congr 1
    rw [Nat.cast_sub hp1, Nat.cast_one, hXdef, div_mul_geom_sum_mul_sub_one]
    ring
  have hone : 1 ≤ baseUnifNrm K (PadicAlgCl p) ^ (-((absRamificationIndex K : ℝ) *
      (p : ℝ) ^ (-((k - artinLevel K η n₀ : ℕ) : ℤ)))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hϖ0 hϖ1 (by
      have : 0 ≤ (absRamificationIndex K : ℝ) * (p : ℝ) ^ (-((k - artinLevel K η n₀ : ℕ) : ℤ)) := by
        positivity
      linarith)
  have hmax : max (nrm K (p : PadicAlgCl p)) ((baseUnifNrm K (PadicAlgCl p) ^ X) ^ (p - 1)) ≤
      nrm K (p : PadicAlgCl p) * baseUnifNrm K (PadicAlgCl p) ^ (-((absRamificationIndex K : ℝ) *
        (p : ℝ) ^ (-((k - artinLevel K η n₀ : ℕ) : ℤ)))) := by
    refine max_le (le_mul_of_one_le_right (nrm_nonneg _) hone) ?_
    rw [hρp, hpe]
  have hpos : 0 < nrm K (p : PadicAlgCl p) :=
    nrm_pos.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have h3 := h.trans (mul_le_mul_of_nonneg_right hmax (nrm_nonneg _))
  rw [mul_comm (nrm K (normTrace (charTower η k) y)), mul_assoc] at h3
  exact le_of_mul_le_mul_left h3 hpos
end GroundTheory.PAdicHodge.SenTateChar
