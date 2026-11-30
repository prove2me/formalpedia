-- Prove2me | solution 1 for Complex.continuousOn_mellinPeanoRemainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:34.419794+00:00
-- url     : https://prove2.me/submissions/1a418ee9-1659-48ff-beb3-ec7a30bcb5e6

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Theorems.hex_85.hex_8a.Thm_Complex_taylorWithinEval_succ_pred

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a)
    {K : ℝ → ℂ} (hK : ContDiffOn ℝ N K (Icc 0 a)) :
    ContinuousOn (mellinPeanoRemainder N a K) (Icc 0 a) := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.2 ha.le
  have hTcont : Continuous (fun x : ℝ => taylorWithinEval K (N - 1) (Icc 0 a) 0 x) := by
    simp_rw [taylor_within_apply, sub_zero]
    exact continuous_finsetSum _ fun k _ => by fun_prop
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    have hlim := taylor_tendsto (convex_Icc (0 : ℝ) a) h0 hK
    have hψ0 : mellinPeanoRemainder N a K 0 =
        (N.factorial : ℝ)⁻¹ • iteratedDerivWithin N K (Icc 0 a) 0 := by
      simp [mellinPeanoRemainder, real_smul]
    have heq : ∀ x ∈ Icc (0 : ℝ) a \ {0},
        mellinPeanoRemainder N a K x =
          (x ^ N)⁻¹ • (K x - taylorWithinEval K N (Icc 0 a) 0 x) +
            (N.factorial : ℝ)⁻¹ • iteratedDerivWithin N K (Icc 0 a) 0 := by
      intro x hx
      have hx0 : x ≠ 0 := hx.2
      have hxN : x ^ N ≠ 0 := pow_ne_zero N hx0
      rw [mellinPeanoRemainder, if_neg hx0, taylorWithinEval_succ_pred hN K a]
      simp only [smul_sub, smul_add]
      have hcancel :
          (x ^ N)⁻¹ • (((N.factorial : ℝ)⁻¹ * x ^ N) •
            iteratedDerivWithin N K (Icc 0 a) 0) =
          (N.factorial : ℝ)⁻¹ • iteratedDerivWithin N K (Icc 0 a) 0 := by
        simp only [smul_smul]
        congr 1
        field_simp [hxN]
      rw [hcancel]
      abel
    have hfirst : Tendsto
        (fun x => (x ^ N)⁻¹ • (K x - taylorWithinEval K N (Icc 0 a) 0 x))
        (nhdsWithin 0 (Icc 0 a \ {0})) (nhds 0) := by
      simpa [sub_zero] using
        hlim.mono_left (nhdsWithin_mono (0 : ℝ) (sdiff_subset (t := ({0} : Set ℝ))))
    have hlim' : Tendsto (mellinPeanoRemainder N a K)
        (nhdsWithin 0 (Icc 0 a \ {0}))
        (nhds (mellinPeanoRemainder N a K 0)) := by
      rw [hψ0]
      have hsum := hfirst.add (tendsto_const_nhds
        (x := (N.factorial : ℝ)⁻¹ • iteratedDerivWithin N K (Icc 0 a) 0))
      have hevent :
          (fun x =>
              (x ^ N)⁻¹ • (K x - taylorWithinEval K N (Icc 0 a) 0 x) +
                (N.factorial : ℝ)⁻¹ • iteratedDerivWithin N K (Icc 0 a) 0) =ᶠ[nhdsWithin 0 (Icc 0 a \ {0})]
            mellinPeanoRemainder N a K := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (heq x hx).symm
      simpa using hsum.congr' hevent
    have hC : ContinuousWithinAt (mellinPeanoRemainder N a K) (Icc 0 a \ {0}) 0 := hlim'
    have hinsert : insert (0 : ℝ) (Icc 0 a \ {0}) = Icc 0 a := by
      rw [insert_sdiff_singleton]
      exact insert_eq_of_mem h0
    rw [← hinsert]
    exact continuousWithinAt_insert_self.2 hC
  · have hne : t ≠ 0 := ht0
    have hEq : EqOn (mellinPeanoRemainder N a K)
        (fun x => (x ^ N : ℝ)⁻¹ • (K x - taylorWithinEval K (N - 1) (Icc 0 a) 0 x))
        (Icc 0 a \ {0}) := by
      intro x hx
      have hx0 : x ≠ 0 := hx.2
      simp [mellinPeanoRemainder, hx0]
    have hcont : ContinuousOn
        (fun x => (x ^ N : ℝ)⁻¹ • (K x - taylorWithinEval K (N - 1) (Icc 0 a) 0 x))
        (Icc 0 a \ {0}) := by
      have hK' : ContinuousOn K (Icc 0 a \ {0}) :=
        hK.continuousOn.mono (sdiff_subset (s := Icc (0 : ℝ) a) (t := ({0} : Set ℝ)))
      have hpow : ContinuousOn (fun x : ℝ => (x ^ N : ℝ)⁻¹) (Icc 0 a \ {0}) :=
        (continuousOn_id.pow N).inv₀ fun x hx => pow_ne_zero N hx.2
      have hT : ContinuousOn (fun x => taylorWithinEval K (N - 1) (Icc 0 a) 0 x)
          (Icc 0 a \ {0}) :=
        hTcont.continuousOn.mono
          (sdiff_subset (s := Icc (0 : ℝ) a) (t := ({0} : Set ℝ)))
      exact hpow.smul (hK'.sub hT)
    have hC : ContinuousWithinAt (mellinPeanoRemainder N a K) (Icc 0 a \ {0}) t :=
      ((hcont.congr hEq).continuousWithinAt ⟨ht, hne⟩)
    have hnhds : 𝓝[Icc (0 : ℝ) a \ {0}] t = 𝓝[Icc 0 a] t := by
      have : ({0} : Set ℝ)ᶜ ∈ 𝓝[Icc 0 a] t :=
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hne)
      rw [sdiff_eq, inter_comm]
      exact nhdsWithin_inter_of_mem this
    change Tendsto (mellinPeanoRemainder N a K) (𝓝[Icc 0 a] t) _
    rw [← hnhds]
    exact hC
end Complex
