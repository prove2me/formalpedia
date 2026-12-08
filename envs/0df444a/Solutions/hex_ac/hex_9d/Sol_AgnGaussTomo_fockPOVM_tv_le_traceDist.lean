-- Prove2me | solution 1 for AgnGaussTomo.fockPOVM_tv_le_traceDist
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T20:57:48.300889+00:00
-- url     : https://prove2.me/submissions/2ac3c27a-f942-424c-b98b-ba1234bc22ef

import Mathlib
import Theorems.hex_c8.hex_a4.Thm_BosonicLearn_effect_trace_pairing
import Theorems.hex_ac.hex_c3.Thm_BosonicLearn_effect_matrix_operator
import Definitions.hex_c2.hex_32.Def_BosonicLearn_FockPOVM
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist

open MeasureTheory
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion traceSize)
open BosonicLearn MarkovChainCLT
open scoped ENNReal ComplexOrder

namespace AgnGaussTomo

private lemma center_effect_norm {I : Type} [Nonempty I]
    (F : Hilbert I →L[ℂ] Hilbert I) (hp : F.IsPositive) (hn : ‖F‖ ≤ 1) :
    ‖F + F - 1‖ ≤ 1 := by
  classical
  let i : I := Classical.arbitrary I
  let _ : Nontrivial (Hilbert I) := ⟨⟨lp.single 2 i (1 : ℂ), 0, fun h => by
    have h' := congrArg (fun v : Hilbert I => v i) h
    simp at h'⟩⟩
  let _ : IsometricContinuousFunctionalCalculus ℝ (Hilbert I →L[ℂ] Hilbert I) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  have h : ‖cfc (fun t : ℝ => t + t - 1) F‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro t ht
    have h₀ : 0 ≤ t := spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hp) ht
    have h₁ := (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans hn)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [cfc_sub .., cfc_add .., cfc_id' ℝ F hp.isSelfAdjoint,
    cfc_const (1 : ℝ) F hp.isSelfAdjoint, map_one] at h
  exact h

private noncomputable def pairing {I : Type} (E X : Matrix I I ℂ) : ℂ :=
  ∑' i, ∑' j, E i j * X j i

private lemma pairing_sub {I : Type} (E : Matrix I I ℂ)
    (F : Hilbert I →L[ℂ] Hilbert I)
    (hF : ∀ (v : Hilbert I) (i : I), HasSum (fun j => E i j * v j) (F v i))
    (ρ σ : State I) :
    pairing E (ρ.coefficients - σ.coefficients) =
      pairing E ρ.coefficients - pairing E σ.coefficients := by
  obtain ⟨a⟩ := ρ.density.1
  obtain ⟨b⟩ := σ.density.1
  have p := effect_trace_pairing E F hF _ a
  have q := effect_trace_pairing E F hF _ b
  unfold pairing
  rw [← p.2.1.tsum_sub q.2.1]
  apply tsum_congr
  intro i
  rw [← (p.1 i).tsum_sub (q.1 i)]
  simp only [Matrix.sub_apply, mul_sub]

private lemma identity_rows {I : Type} [DecidableEq I] (v : Hilbert I) (i : I) :
    HasSum (fun j => (1 : Matrix I I ℂ) i j * v j) ((1 : Hilbert I →L[ℂ] Hilbert I) v i) := by
  change HasSum _ (v i)
  convert hasSum_ite_eq i (v i) using 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

private lemma re_trace_one {I : Type} [DecidableEq I] (ρ : State I) :
    (pairing 1 ρ.coefficients).re = 1 := by
  obtain ⟨e⟩ := ρ.density.1
  have h := (effect_trace_pairing (1 : Matrix I I ℂ) 1 identity_rows _ e).2.1
  have diag (i : I) : (∑' j, (1 : Matrix I I ℂ) i j * ρ.coefficients j i) = ρ.coefficients i i := by
    simp [Matrix.one_apply, ite_mul]
  simp_rw [diag] at h
  unfold pairing
  simp_rw [diag]
  rw [Complex.re_tsum h]
  exact ρ.density.2.2.2

/-- Total variation of the outcome laws of a Fock POVM is bounded by the trace
distance of its inputs. This applies to arbitrary density operators. -/
theorem fockPOVM_tv_le_traceDist {I O : Type} [DecidableEq I] [MeasurableSpace O]
    (P : FockPOVM I O) (ρ σ : State I) :
    ENNReal.ofReal (tvDist (P.law ρ.coefficients) (P.law σ.coefficients)) ≤
      traceDist ρ.coefficients σ.coefficients := by
  classical
  rcases isEmpty_or_nonempty I with he | he
  · have h := ρ.density.2.2.2
    simp at h
  unfold traceDist traceSize
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  apply le_iInf
  intro e
  have cost : 0 ≤ ∑' k, ‖e.left k‖ * ‖e.right k‖ :=
    tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have bound : tvDist (P.law ρ.coefficients) (P.law σ.coefficients) ≤
      (∑' k, ‖e.left k‖ * ‖e.right k‖) / 2 := by
    refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
    rintro _ ⟨B, hB, rfl⟩
    let E := P.effect B
    obtain ⟨F, hn, hp, hF, _⟩ := effect_matrix_operator E (P.effect_form B hB)
    have hdiff := pairing_sub E F hF ρ σ
    have hid := pairing_sub 1 1 identity_rows ρ σ
    have hiz : (pairing 1 (ρ.coefficients - σ.coefficients)).re = 0 := by
      rw [hid, Complex.sub_re, re_trace_one, re_trace_one, sub_self]
    have p := effect_trace_pairing E F hF _ e
    have q := effect_trace_pairing (1 : Matrix I I ℂ) 1 identity_rows _ e
    let G := F + F - 1
    have hG : ‖G‖ ≤ 1 := center_effect_norm F hp hn
    have hterm (k : ℕ) : ‖inner ℂ (e.right k) (G (e.left k))‖ ≤ ‖e.left k‖ * ‖e.right k‖ := by
      rw [mul_comm]
      apply (norm_inner_le_norm _ _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (G.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hG (norm_nonneg (e.left k)))
    have hsum := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm e.summable
    have hg : (∑' k, inner ℂ (e.right k) (G (e.left k))) =
        pairing E (ρ.coefficients - σ.coefficients) + pairing E (ρ.coefficients - σ.coefficients)
          - pairing 1 (ρ.coefficients - σ.coefficients) := by
      simp only [G, sub_apply, add_apply, inner_sub_right,
        inner_add_right, pairing, p.2.2.2, q.2.2.2]
      rw [(p.2.2.1.add p.2.2.1).tsum_sub q.2.2.1, p.2.2.1.tsum_add p.2.2.1]
    have hr := Complex.abs_re_le_norm (∑' k, inner ℂ (e.right k) (G (e.left k)))
    have inequality := hr.trans ((norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm e.summable))
    rw [hg, Complex.sub_re, Complex.add_re, hiz, sub_zero, hdiff, Complex.sub_re,
      ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at inequality
    rw [P.law_born _ ρ.density B hB, P.law_born _ σ.density B hB,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    apply (abs_max_sub_max_le_abs _ _ _).trans
    change |(pairing E ρ.coefficients).re - (pairing E σ.coefficients).re| ≤ _
    linarith
  calc
    _ ≤ ENNReal.ofReal ((∑' k, ‖e.left k‖ * ‖e.right k‖) / 2) * 2 :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal bound) _
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num only [ENNReal.ofReal_ofNat]
      exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

end AgnGaussTomo

open AgnGaussTomo
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
theorem solution {I O : Type} [DecidableEq I] [MeasurableSpace O]
    (P : FockPOVM I O) (ρ σ : State I) :
    ENNReal.ofReal (tvDist (P.law ρ.coefficients) (P.law σ.coefficients)) ≤
      traceDist ρ.coefficients σ.coefficients := AgnGaussTomo.fockPOVM_tv_le_traceDist P ρ σ
