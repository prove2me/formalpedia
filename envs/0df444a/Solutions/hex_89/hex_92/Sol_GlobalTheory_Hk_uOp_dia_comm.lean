-- Prove2me | solution 1 for GlobalTheory.Hk.uOp_dia_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:41.432743+00:00
-- url     : https://prove2.me/submissions/c35bd84e-5747-4a9e-b951-76f9551e71da

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_Hk_UDia_key
import Theorems.hex_b1.hex_16.Thm_GlobalTheory_Hk_UDia_cast_toNat_emod
import Theorems.hex_33.hex_e7.Thm_GlobalTheory_Hk_UDia_toNat_emod_lt
import Theorems.hex_cf.hex_19.Thm_GlobalTheory_Hk_UDia_eq_of_cast_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory.Hk.UDia
namespace GlobalTheory.Hk
theorem _root_.solution : ∀ (N l q : ℕ) (k d : ℤ) (ρ : SL(2, ℤ)), 0 < N → 0 < l → q.Prime →
    q ∣ N * l → GlobalTheory.Hk.IsDia N l d ρ → ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k,
    GlobalTheory.Hk.uOp q (GlobalTheory.Hk.dia k ρ ⇑f) = GlobalTheory.Hk.dia k ρ (GlobalTheory.Hk.uOp q ⇑f) := by
  intro N l q k d ρ _ _ hqp hqNl hρ f
  have hq : 0 < q := hqp.pos
  have hcN := hρ.1
  have hdetZ : ρ 0 0 * ρ 1 1 - ρ 0 1 * ρ 1 0 = 1 := by
    have := ρ.det_coe; rwa [Matrix.det_fin_two] at this
  have hdiv : ((N * l : ℕ) : ℤ) ∣ ρ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcN
  have hcq : ((ρ 1 0 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (by exact_mod_cast hqNl) hdiv)
  have had : ((ρ 0 0 : ℤ) : ZMod q) * ((ρ 1 1 : ℤ) : ZMod q) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod q)) hdetZ
    push_cast at h; rw [hcq] at h; linear_combination h
  set a : ℤ := ρ 0 0
  set b : ℤ := ρ 0 1
  set dd : ℤ := ρ 1 1
  let φ : ℕ → ℕ := fun i => ((a * (a * i - b)) % (q : ℤ)).toNat
  let ψ : ℕ → ℕ := fun i => ((dd * (dd * i + b)) % (q : ℤ)).toNat
  funext τ
  simp only [GlobalTheory.Hk.dia]
  rw [ModularForm.SL_slash_apply]
  simp only [GlobalTheory.Hk.uOp]
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range q, (⇑f ∣[k] ρ) (ofComplex (((τ : ℂ) + i) / q)) =
      f (ofComplex ((((ρ • τ : ℍ) : ℂ) + (φ i : ℕ)) / q)) * denom ρ τ ^ (-k) := by
    intro i _
    have hX : ((q : ℕ) : ℤ) ∣ a * i + i * (φ i) * ρ 1 0 - (φ i) * dd - b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [cast_toNat_emod hq, hcq]
      push_cast
      linear_combination (-(((a : ℤ) : ZMod q) * i - b)) * had
    obtain ⟨Y, hY⟩ := hX
    exact key f ρ hcN hq i (φ i) Y (by linear_combination -hY) τ
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_
  · intro i _; simpa using toNat_emod_lt hq _
  · intro i _; simpa using toNat_emod_lt hq _
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi
    apply eq_of_cast_eq (toNat_emod_lt hq _) hi
    simp only [ψ, φ]
    rw [cast_toNat_emod hq]; push_cast; rw [cast_toNat_emod hq]; push_cast
    linear_combination ((((a : ℤ) : ZMod q) * dd + 1) * i - dd * b) * had
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi
    apply eq_of_cast_eq (toNat_emod_lt hq _) hi
    simp only [ψ, φ]
    rw [cast_toNat_emod hq]; push_cast; rw [cast_toNat_emod hq]; push_cast
    linear_combination ((((a : ℤ) : ZMod q) * dd + 1) * i + a * b) * had
  · intro i _; rfl
end GlobalTheory.Hk
