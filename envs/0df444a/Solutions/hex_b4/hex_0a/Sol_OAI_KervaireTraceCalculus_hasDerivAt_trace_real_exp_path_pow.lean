-- Prove2me | solution 1 for OAI.KervaireTraceCalculus.hasDerivAt_trace_real_exp_path_pow
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T18:33:11.546425+00:00
-- url     : https://prove2.me/submissions/cccbf809-d10b-4f35-bdf5-99fc14a6c9ac

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus

open OAI OAI.KervaireTraceCalculus
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped Topology
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedRing E]
  [NormedAlgebra 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
theorem kt_pow (τ : E →L[𝕜] F)
    (hτ : ∀ a b : E, τ (a * b) = τ (b * a))
    {f : 𝕜 → E} {f' : E} {x : 𝕜} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun y => τ (f y ^ n)) (n • τ (f x ^ (n - 1) * f')) x := by
  have key : ∀ n : ℕ, HasDerivAt (fun y => f y ^ n)
      (∑ k ∈ Finset.range n, f x ^ k * f' * f x ^ (n - 1 - k)) x := by
    intro n
    induction n with
    | zero => simpa using hasDerivAt_const x (1 : E)
    | succ n ih =>
      have := ih.fun_mul hf
      simp only [← pow_succ] at this
      convert this using 1
      rw [Finset.sum_range_succ, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' := Finset.mem_range.1 hk
        rw [mul_assoc (f x ^ k * f') _ (f x), ← pow_succ]
        congr 2; omega
      · simp
  have h1 := τ.hasFDerivAt.comp_hasDerivAt x (key n)
  refine HasDerivAt.congr_deriv (h1 : HasDerivAt (fun y => τ (f y ^ n)) _ x) ?_
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range n, τ (f x ^ k * f' * f x ^ (n - 1 - k)) = τ (f x ^ (n - 1) * f') := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [hτ, ← mul_assoc, ← pow_add]
    congr 3; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

theorem solution (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (U C : A) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => τ ((U * NormedSpace.exp (y • C)) ^ n))
      ((n : ℂ) * τ ((U * NormedSpace.exp (t • C)) ^ n * C)) t := by
  have hf : HasDerivAt (fun y : ℝ => U * NormedSpace.exp (y • C))
      (U * (NormedSpace.exp (t • C) * C)) t :=
    (hasDerivAt_exp_smul_const C t).const_mul U
  have h := kt_pow (τ.restrictScalars ℝ) (fun a b => hτ a b) hf n
  refine HasDerivAt.congr_deriv (h : HasDerivAt (fun y : ℝ => τ ((U * NormedSpace.exp (y • C)) ^ n)) _ t) ?_
  rcases n with _ | n
  · simp
  · rw [nsmul_eq_mul]
    congr 1
    change τ ((U * NormedSpace.exp (t • C)) ^ (n + 1 - 1) * (U * (NormedSpace.exp (t • C) * C))) = _
    congr 1
    rw [Nat.add_sub_cancel, pow_succ]
    noncomm_ring
