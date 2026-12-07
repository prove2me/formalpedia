-- Prove2me | solution 1 for UpperTheory.V.Odd.thmBcFree_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:57.63961+00:00
-- url     : https://prove2.me/submissions/7c38ab63-a3d6-4b0e-9287-5d8f2b18d6bd

import Definitions.hex_37.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_KillPow
import Definitions.hex_81.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LenPow
import Definitions.hex_85.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_Imports
import Definitions.hex_24.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActEx
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ProdVal
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AtPrime
import Definitions.hex_29.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DegExistsLift
import Mathlib
import Definitions.hex_b6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ThmBcOfPsiBound
import Theorems.hex_ce.hex_9f.Thm_UpperTheory_V_Odd_stickBound
import Theorems.hex_70.hex_42.Thm_UpperTheory_V_Odd_primeBound_of
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_f9.hex_fa.Thm_UpperTheory_V_Odd_congr
import Theorems.hex_c1.hex_76.Thm_UpperTheory_V_Odd_deg
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
namespace UpperTheory.V.Odd
private theorem log_bnd_le_mul_log (F t e : ℕ) (hF : 0 < F) (ht : 2 ≤ t) (he : e + 1 ≤ t) :
    Real.log (bnd F (e + 1)) ≤ (2 * t + 5) * Real.log (t * F) := by
  have htF : 2 ≤ t * F := le_trans ht (Nat.le_mul_of_pos_right t hF)
  have h1 : 16 ≤ (t * F) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (t * F) ^ 4 := Nat.pow_le_pow_left htF 4
  have h2 : F ^ (e + 1 + 1) ≤ (t * F) ^ (t + 1) :=
    calc F ^ (e + 1 + 1) ≤ (t * F) ^ (e + 1 + 1) :=
          Nat.pow_le_pow_left (Nat.le_mul_of_pos_left F (by omega)) _
      _ ≤ (t * F) ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (e + 1).factorial ≤ (t * F) ^ t :=
    calc (e + 1).factorial ≤ (e + 1) ^ (e + 1) := Nat.factorial_le_pow _
      _ ≤ t ^ (e + 1) := Nat.pow_le_pow_left he _
      _ ≤ t ^ t := Nat.pow_le_pow_right (by omega) he
      _ ≤ (t * F) ^ t := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right t hF) _
  have hnat : 16 * F ^ (e + 1 + 1) * (e + 1).factorial ≤ (t * F) ^ (2 * t + 5) := by
    calc 16 * F ^ (e + 1 + 1) * (e + 1).factorial
        ≤ (t * F) ^ 4 * (t * F) ^ (t + 1) * (t * F) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (t * F) ^ (2 * t + 5) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  have hreal : bnd F (e + 1) ≤ ((t : ℝ) * F) ^ (2 * t + 5) := by
    unfold bnd
    exact_mod_cast hnat
  have hpos : 0 < bnd F (e + 1) := by
    unfold bnd
    positivity
  calc Real.log (bnd F (e + 1)) ≤ Real.log (((t : ℝ) * F) ^ (2 * t + 5)) :=
        Real.log_le_log hpos hreal
    _ = (2 * t + 5) * Real.log (t * F) := by
        rw [Real.log_pow]
        push_cast
        ring
private theorem thmBc_of (hD : ∀ (M : AbF) (e q d : ℕ), PrimePair M.m q d → ∀ (E : Type) [Field E] [NumberField E], IsCompField M e q d E → ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ Module.finrank ℚ E → l ∣ M.deg) (hS : ∃ C : ℝ, 0 ≤ C ∧ StickBound C) (hP : PrimeBound) : ThmBcFree := by
  obtain ⟨C, hC0, hSt⟩ := hS
  refine ⟨C, ?_⟩
  intro M e t q d he ht hpp E _ _ _ hcomp
  have hmem : condF E ∈ {N : ℕ | 0 < N ∧ Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ)} := by
    unfold condF
    apply Nat.sInf_mem
    unfold IsCompField at hcomp
    obtain ⟨N, hN0, j, -⟩ := hcomp
    exact ⟨N, Nat.pos_of_ne_zero hN0.out, ⟨j⟩⟩
  obtain ⟨hFpos, hemb⟩ := hmem
  have hdvd : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ Module.finrank ℚ E → l ∣ M.deg :=
    hD M e q d hpp E hcomp
  haveI : NeZero M.m := NeZero.of_pos M.pos
  have hdeg : M.deg ≠ 0 := by
    unfold AbF.deg
    exact Subgroup.index_ne_zero_of_finite
  unfold VVminusLe minusBound
  intro Ω _ _ _ ld
  set F := condF E with hFdef
  set dE := Module.finrank ℚ E with hdE
  refine ⟨?_, ?_⟩
  · intro p _ e' hp2 he' _
    by_cases hpd : p ∣ dE
    · have hpc : Procyc E Ω p := by
        unfold Procyc
        exact Or.inl hp2
      exact (hSt E Ω F hFpos hemb p (ld p) hpc e' he').1
    · exact (hP E Ω F hFpos hemb ld e' he').1 p hp2 hpd
  · intro S hS2
    rw [← Finset.sum_filter_add_sum_filter_not S (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE)]
    have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hFpos
    have ht1 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hlogtF : 0 ≤ Real.log ((t : ℝ) * F) := Real.log_nonneg (by nlinarith)
    have hd0 : (0 : ℝ) ≤ dE := Nat.cast_nonneg _
    have hA : ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE),
        Real.log ((l : ℕ) : ℝ) * ∑ e' ∈ Finset.Ico 1 t, ((minusLen (ld (l : ℕ)) e').toNat : ℝ) ≤
        3 * dE * t ^ 2 * Real.log (t * F) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ e' ∈ Finset.Ico 1 t, ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE),
            Real.log ((l : ℕ) : ℝ) * ((minusLen (ld (l : ℕ)) e').toNat : ℝ)
          ≤ ∑ e' ∈ Finset.Ico 1 t, (dE : ℝ) * ((2 * t + 5) * Real.log (t * F)) := by
            apply Finset.sum_le_sum
            intro e' he'
            rw [Finset.mem_Ico] at he'
            have hb := (hP E Ω F hFpos hemb ld e' he'.1).2
              (S.filter (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE)) (by
                intro l hl
                rw [Finset.mem_filter] at hl
                exact ⟨hS2 l hl.1, hl.2⟩)
            calc _ ≤ (dE : ℝ) * Real.log (bnd F (e' + 1)) := hb
              _ ≤ _ := mul_le_mul_of_nonneg_left
                  (log_bnd_le_mul_log F t e' hFpos ht (by omega)) hd0
        _ = ((t - 1 : ℕ) : ℝ) * ((dE : ℝ) * ((2 * t + 5) * Real.log (t * F))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ 3 * dE * t ^ 2 * Real.log (t * F) := by
            rw [Nat.cast_sub (by omega : 1 ≤ t)]
            push_cast
            have key : ((t : ℝ) - 1) * (2 * t + 5) ≤ 3 * t ^ 2 := by nlinarith
            have := mul_le_mul_of_nonneg_right key (mul_nonneg hd0 hlogtF)
            nlinarith
    have hB : ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ ¬ (l : ℕ) ∣ dE),
        Real.log ((l : ℕ) : ℝ) * ∑ e' ∈ Finset.Ico 1 t, ((minusLen (ld (l : ℕ)) e').toNat : ℝ) ≤
        C * ∑ l ∈ M.deg.primeFactors.erase 2,
          (l : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) ^ 2 * Real.log (t * l * F) ^ 2 := by
      have hterm : ∀ l ∈ S.filter (fun l : Nat.Primes => ¬ ¬ (l : ℕ) ∣ dE),
          Real.log ((l : ℕ) : ℝ) * ∑ e' ∈ Finset.Ico 1 t, ((minusLen (ld (l : ℕ)) e').toNat : ℝ) ≤
          C * (((l : ℕ) : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) ^ 2 *
            Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2) := by
        intro l hl
        rw [Finset.mem_filter, not_not] at hl
        haveI : Fact (l : ℕ).Prime := ⟨l.2⟩
        have hp2 := hS2 l hl.1
        have hpc : Procyc E Ω (l : ℕ) := by
          unfold Procyc
          exact Or.inl hp2
        have hl1 : (1 : ℝ) ≤ ((l : ℕ) : ℝ) := by exact_mod_cast l.2.one_le
        have hK : 0 ≤ C * ((l : ℕ) : ℝ) * (dE : ℝ) ^ 2 := by positivity
        rw [Finset.mul_sum]
        calc ∑ e' ∈ Finset.Ico 1 t, Real.log ((l : ℕ) : ℝ) * ((minusLen (ld (l : ℕ)) e').toNat : ℝ)
            ≤ ∑ e' ∈ Finset.Ico 1 t, C * ((l : ℕ) : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) *
                Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2 := by
              apply Finset.sum_le_sum
              intro e' he'
              rw [Finset.mem_Ico] at he'
              have h1 := (hSt E Ω F hFpos hemb (l : ℕ) (ld (l : ℕ)) hpc e' he'.1).2
              have he1 : (1 : ℝ) ≤ e' := by exact_mod_cast he'.1
              have het : (e' : ℝ) + 1 ≤ t := by exact_mod_cast he'.2
              have hge1 : (1 : ℝ) ≤ e' * ((l : ℕ) : ℝ) * F :=
                one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he1 hl1) hF1
              have hlogle : Real.log (e' * ((l : ℕ) : ℝ) * F) ≤ Real.log (t * ((l : ℕ) : ℝ) * F) := by
                apply Real.log_le_log (by linarith)
                have : (e' : ℝ) ≤ t := by linarith
                gcongr
              have hlog0' : 0 ≤ Real.log (e' * ((l : ℕ) : ℝ) * F) := Real.log_nonneg hge1
              have hsq : Real.log (e' * ((l : ℕ) : ℝ) * F) ^ 2 ≤ Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2 :=
                pow_le_pow_left₀ hlog0' hlogle 2
              have hm := mul_le_mul het hsq (sq_nonneg _) (by linarith)
              calc Real.log ((l : ℕ) : ℝ) * ((minusLen (ld (l : ℕ)) e').toNat : ℝ)
                  = ((minusLen (ld (l : ℕ)) e').toNat : ℝ) * Real.log ((l : ℕ) : ℝ) := mul_comm _ _
                _ ≤ _ := h1
                _ = (C * ((l : ℕ) : ℝ) * (dE : ℝ) ^ 2) *
                      (((e' : ℝ) + 1) * Real.log (e' * ((l : ℕ) : ℝ) * F) ^ 2) := by ring
                _ ≤ (C * ((l : ℕ) : ℝ) * (dE : ℝ) ^ 2) *
                      ((t : ℝ) * Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2) :=
                    mul_le_mul_of_nonneg_left hm hK
                _ = _ := by ring
          _ = ((t - 1 : ℕ) : ℝ) * (C * ((l : ℕ) : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) *
                Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ e' ∈ Finset.Ico 1 t, 0 + C * (((l : ℕ) : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) ^ 2 *
                Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2) := by
              rw [Finset.sum_const_zero, zero_add, Nat.cast_sub (by omega : 1 ≤ t)]
              push_cast
              have hK2 : 0 ≤ C * ((l : ℕ) : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) *
                  Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2 := by positivity
              nlinarith
          _ = _ := by rw [Finset.sum_const_zero, zero_add]
      calc _ ≤ ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ ¬ (l : ℕ) ∣ dE),
            C * (((l : ℕ) : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) ^ 2 * Real.log (t * ((l : ℕ) : ℝ) * F) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = C * ∑ m ∈ (S.filter (fun l : Nat.Primes => ¬ ¬ (l : ℕ) ∣ dE)).image
              (fun p : Nat.Primes => (p : ℕ)),
              ((m : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) ^ 2 * Real.log (t * (m : ℝ) * F) ^ 2) := by
            rw [← Finset.mul_sum]
            congr 1
            exact (Finset.sum_image
              (f := fun m : ℕ => (m : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) ^ 2 * Real.log (t * (m : ℝ) * F) ^ 2)
              (s := S.filter (fun l : Nat.Primes => ¬ ¬ (l : ℕ) ∣ dE))
              (g := fun p : Nat.Primes => (p : ℕ))
              (fun a _ b _ h => Nat.Primes.coe_nat_injective h)).symm
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hC0
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
              rw [Finset.mem_filter, not_not] at hp
              rw [Finset.mem_erase, Nat.mem_primeFactors]
              exact ⟨hS2 p hp.1, p.2, hdvd p p.2 (hS2 p hp.1) hp.2, hdeg⟩
            · intro m _ _
              positivity
    exact add_le_add hA hB
end UpperTheory.V.Odd
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
open UpperTheory UpperTheory.V UpperTheory.V.Odd
namespace UpperTheory.V.Odd
theorem _root_.solution (h : PsiBound) : ThmBcFree := thmBc_of deg stickBound (primeBound_of h)
end UpperTheory.V.Odd
