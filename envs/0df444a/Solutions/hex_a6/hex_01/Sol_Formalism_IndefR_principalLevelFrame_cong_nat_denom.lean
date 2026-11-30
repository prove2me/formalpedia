-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.cong_nat_denom
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:13:17.310094+00:00
-- url     : https://prove2.me/submissions/d992c803-3933-417f-98ae-c3d5d000b1dd

import Definitions.hex_15.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNatCastEqOneTmul
import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame

theorem aux_mul {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range := by
  have halg : IsAlgebraic ℤ e := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨d, hd, hi⟩ := halg.exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  have h : IsIntegral ℤ ((d.natAbs : K) * e) := by
    rcases Int.natAbs_eq d with h | h
    · have : (d.natAbs : K) * e = d • e := by
        rw [zsmul_eq_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi
    · have : (d.natAbs : K) * e = -(d • e) := by
        rw [zsmul_eq_mul, ← neg_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi.neg
  exact ⟨⟨_, h⟩, rfl⟩
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
theorem _root_.solution (x : ReciprocityTheory.Aut.AL L) : ∃ d : ℕ, 0 < d ∧ (d : ReciprocityTheory.Aut.AL L) * x ∈ ReciprocityTheory.Aut.ALint L  := by
  have adele : ∀ f : ReciprocityTheory.Aut.AFplus L, ∃ m : ℕ, 1 ≤ m ∧
      ∀ v : HeightOneSpectrum (𝓞 L⁺), (m : v.adicCompletion L⁺) * f v ∈ v.adicCompletionIntegers L⁺ := by
    intro f
    have bad : {v : HeightOneSpectrum (𝓞 L⁺) | f v ∉ v.adicCompletionIntegers L⁺}.Finite :=
      Filter.eventually_cofinite.mp f.2
    have one : ∀ v : HeightOneSpectrum (𝓞 L⁺), ∃ m : ℕ, 1 ≤ m ∧ (m : v.adicCompletion L⁺) * f v ∈ v.adicCompletionIntegers L⁺ := by
      intro v
      set N := Ideal.absNorm v.asIdeal with hN
      have N0 : N ≠ 0 := by
        rw [hN, Ne, Ideal.absNorm_eq_zero_iff]
        exact v.ne_bot
      have Nmem : (N : 𝓞 L⁺) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
      have lt : ‖(N : v.adicCompletion L⁺)‖ < 1 := by
        have h1 : (N : v.adicCompletion L⁺) = ((algebraMap (𝓞 L⁺) L⁺ (N : 𝓞 L⁺) : L⁺) : v.adicCompletion L⁺) := by
          rw [map_natCast]
          exact (map_natCast (algebraMap L⁺ (v.adicCompletion L⁺)) N).symm
        rw [h1]
        refine Valued.toNormedField.norm_lt_one_iff.mpr ?_
        rw [v.valuedAdicCompletion_eq_valuation', v.valuation_lt_one_iff_dvd]
        exact Ideal.dvd_span_singleton.mpr Nmem
      have t : Filter.Tendsto (fun k : ℕ => (N : v.adicCompletion L⁺) ^ k * f v) Filter.atTop (nhds 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const (f v)
        rwa [zero_mul] at this
      have nb : {x : v.adicCompletion L⁺ | ‖x‖ < 1} ∈ nhds (0 : v.adicCompletion L⁺) := by
        have : {x : v.adicCompletion L⁺ | ‖x‖ < 1} = Metric.ball 0 1 := by
          ext x; simp [Metric.mem_ball, dist_zero_right]
        rw [this]; exact Metric.ball_mem_nhds _ one_pos
      obtain ⟨k, hk⟩ := (t.eventually nb).exists
      refine ⟨N ^ k, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero N0), ?_⟩
      rw [Nat.cast_pow]
      exact Valued.toNormedField.norm_le_one_iff.mp (le_of_lt hk)
    choose g g1 g2 using one
    set M := ∏ v ∈ bad.toFinset, g v with hM
    refine ⟨M, Finset.one_le_prod' fun v _ => g1 v, fun v => ?_⟩
    by_cases hv : f v ∈ v.adicCompletionIntegers L⁺
    · exact mul_mem (natCast_mem _ M) hv
    · have : g v ∣ M := Finset.dvd_prod_of_mem g (bad.mem_toFinset.mpr hv)
      obtain ⟨q, hq⟩ := this
      rw [hq, Nat.cast_mul, mul_comm (g v : v.adicCompletion L⁺), mul_assoc]
      exact mul_mem (natCast_mem _ q) (g2 v)
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, Nat.one_pos, by rw [mul_zero]; exact zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨m, hm, h1⟩ := hx
    obtain ⟨m', hm', h2⟩ := hy
    refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
    have e : ((m * m' : ℕ) : ReciprocityTheory.Aut.AL L) * (x + y)
        = (m' : ReciprocityTheory.Aut.AL L) * ((m : ReciprocityTheory.Aut.AL L) * x)
          + (m : ReciprocityTheory.Aut.AL L) * ((m' : ReciprocityTheory.Aut.AL L) * y) := by
      push_cast; ring
    rw [e]
    exact add_mem (mul_mem (natCast_mem _ _) h1) (mul_mem (natCast_mem _ _) h2)
  | tmul c f =>
    obtain ⟨m, hm, r, hr⟩ := aux_mul c
    obtain ⟨m', hm', h2⟩ := adele f
    refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
    have e : ((m * m' : ℕ) : ReciprocityTheory.Aut.AL L) * (c ⊗ₜ[L⁺] f)
        = (((m : L) * c) ⊗ₜ[L⁺] (1 : ReciprocityTheory.Aut.AFplus L)) *
          ((1 : L) ⊗ₜ[L⁺] ((m' : ReciprocityTheory.Aut.AFplus L) * f)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Nat.cast_mul]
      have u : ((m : ReciprocityTheory.Aut.AL L)) = (m : L) ⊗ₜ[L⁺] 1 := rfl
      have w : ((m' : ReciprocityTheory.Aut.AL L)) = (1 : L) ⊗ₜ[L⁺] (m' : ReciprocityTheory.Aut.AFplus L) := by
        exact (map_natCast (Algebra.TensorProduct.includeRight : ReciprocityTheory.Aut.AFplus L →ₐ[L⁺] ReciprocityTheory.Aut.AL L) m').symm
      rw [u, w, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]
    unfold ReciprocityTheory.Aut.ALint
    refine mul_mem (Subring.subset_closure (Or.inl ⟨r, ?_⟩))
      (Subring.subset_closure (Or.inr ⟨(m' : ReciprocityTheory.Aut.AFplus L) * f, fun v => h2 v, rfl⟩))
    rw [← hr]

