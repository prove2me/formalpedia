-- Prove2me | solution 1 for GlobalTheory.SubringSeries.funEq_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:28.004894+00:00
-- url     : https://prove2.me/submissions/54276ac0-41d3-4a33-b862-52cbe61887ee

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_2a.hex_1b.Thm_GlobalTheory_SubringSeries_C_mem
import Theorems.hex_ef.hex_91.Thm_GlobalTheory_SubringSeries_psubst_sub_mem
import Theorems.hex_76.hex_df.Thm_GlobalTheory_SubringSeries_psubst_mem
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_SubringSeries_pow_congr
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_SubringSeries_mem_of_subst_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution [CharZero K] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) {f : PowerSeries K}
    (h1 : PowerSeries.coeff 1 f = 1)
    (hden : ∀ n, ∃ k, p ^ k ∣ n ∧ (p : K) ^ k * PowerSeries.coeff n f ∈ A)
    (hg : ∀ n, PowerSeries.coeff n (f - (p : K)⁻¹ • f.subst (PowerSeries.X ^ q : PowerSeries K)) ∈ A)
    (Ψ : MvPowerSeries κ K →+* MvPowerSeries κ K)
    (hΨ0 : ∀ P, constantCoeff P = 0 → constantCoeff (Ψ P) = 0)
    (hΨf : ∀ P, constantCoeff P = 0 → Ψ (f.subst P) = f.subst (Ψ P))
    (hΨc : ∀ P ∈ intS A κ, ∃ y ∈ intS A κ, Ψ P = P ^ q + p * y)
    (hΨo : ∀ D N, HasOrd (N + 1) D → HasOrd (N + 2) (Ψ D))
    {t : MvPowerSeries κ K} (ht : constantCoeff t = 0)
    (hf : f.subst t - C (p : K)⁻¹ * Ψ (f.subst t) ∈ intS A κ) : t ∈ intS A κ := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp
  let L : MvPowerSeries κ K →+ MvPowerSeries κ K :=
    AddMonoidHom.id _ - (AddMonoidHom.mulLeft (C (p : K)⁻¹)).comp Ψ.toAddMonoidHom
  have hL : ∀ F, L F = F - C (p : K)⁻¹ * Ψ F := fun _ => rfl
  refine mem_of_subst_mem h1 ((intS A κ).toAddSubgroup.comap L) ?_ ?_ ht hf
  · intro P hP hP0
    change L _ ∈ intS A κ
    have hPS := PowerSeries.HasSubst.of_constantCoeff_zero hP0
    have hXq : PowerSeries.HasSubst (PowerSeries.X ^ q : PowerSeries K) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hq])
    have hPq : constantCoeff (P ^ q) = 0 := by simp [hP0, hq]
    have e1 : (f - (p : K)⁻¹ • f.subst (PowerSeries.X ^ q : PowerSeries K)).subst P =
        f.subst P - C (p : K)⁻¹ * f.subst (P ^ q) := by
      rw [PowerSeries.subst_sub hPS, PowerSeries.subst_smul hPS, PowerSeries.subst_comp_subst_apply hXq hPS,
        PowerSeries.subst_pow hPS, PowerSeries.subst_X hPS, smul_eq_C_mul]
    have m1 := psubst_mem hPS hP hg
    obtain ⟨y, hy, hyP⟩ := hΨc P hP
    have m2 := psubst_sub_mem (A := A) (PowerSeries.HasSubst.of_constantCoeff_zero (hΨ0 P hP0))
      (PowerSeries.HasSubst.of_constantCoeff_zero hPq) f (p : K)⁻¹ (fun d => by
        obtain ⟨k, hk, hkA⟩ := hden d
        obtain ⟨z, hz, e⟩ := pow_congr (intS A κ) p ((intS A κ).pow_mem hP q) hy hyP hk
        have : C ((p : K)⁻¹ * PowerSeries.coeff d f) * ((p : MvPowerSeries κ K) ^ (k + 1) * z) =
            C ((p : K) ^ k * PowerSeries.coeff d f) * z := by
          rw [← map_natCast (C : K →+* MvPowerSeries κ K), ← map_pow, ← mul_assoc, ← map_mul]
          congr 2
          rw [pow_succ]
          field_simp
        rw [e, this]
        exact (intS A κ).mul_mem (C_mem hkA) hz)
    rw [e1] at m1
    rw [hL, hΨf P hP0]
    convert (intS A κ).sub_mem m1 m2 using 1
    ring
  · intro D hD N ho n hn
    have := (show L D ∈ intS A κ from hD) n
    rwa [hL, map_sub, coeff_C_mul, hΨo D N ho n (by omega), mul_zero, sub_zero] at this
end GlobalTheory.SubringSeries
