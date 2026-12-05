-- Prove2me | solution 1 for FlowCalculus.eq_of_apply_eq_flow_apply
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:34:42.367425+00:00
-- url     : https://prove2.me/submissions/9697b685-db1b-46e2-a789-62314142c2ef

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Theorems.hex_4c.hex_64.Thm_FiniteEnergyPlane_injOn_ball_of_hasStrictFDerivAt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Filter Topology NNReal

set_option autoImplicit false


namespace FlowCalculus

theorem eq_of_apply_eq_flow_apply_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (hΦ : ContDiff ℝ 1 (fun p : ℝ × E => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (e : ℂ → E) (he : ContDiff ℝ 1 e) (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ L) (hinj : Set.InjOn e L)
    (hD : ∀ z ∈ K, Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 (e p.2)) (0, z))) :
    ∃ δ > 0, ∀ z₁ ∈ L, ∀ z₂ ∈ K, ∀ t : ℝ, |t| < δ → e z₁ = Φ t (e z₂) → z₁ = z₂ := by
  set F : ℝ × ℂ → E := fun p => Φ p.1 (e p.2) with hF_def
  have hF : ContDiff ℝ 1 F := hΦ.comp (contDiff_fst.prodMk (he.comp contDiff_snd))
  by_contra hcon
  push_neg at hcon
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose z₁ hz₁ z₂ hz₂ t ht heq hne using fun n : ℕ => hcon _ (hδ n)
  -- a convergent subsequence of the pairs
  have hLK : IsCompact (L ×ˢ K) := hL.prod hK
  obtain ⟨⟨a, b⟩, hab, φ, hφ, hlim⟩ := hLK.tendsto_subseq (x := fun n => (z₁ n, z₂ n))
    (fun n => ⟨hz₁ n, hz₂ n⟩)
  have ha : a ∈ L := hab.1
  have hb : b ∈ K := hab.2
  have h1 : Tendsto (fun n => z₁ (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => z₂ (φ n)) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero_norm (fun n => (ht n).le) hu
  have ht0' : Tendsto (fun n => t (φ n)) atTop (𝓝 0) := ht0.comp hφ.tendsto_atTop
  -- the limits agree
  have hFc : Continuous F := hF.continuous
  have hlimL : Tendsto (fun n => F (0, z₁ (φ n))) atTop (𝓝 (F (0, a))) :=
    (hFc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h1)
  have hlimR : Tendsto (fun n => F (t (φ n), z₂ (φ n))) atTop (𝓝 (F (0, b))) :=
    (hFc.tendsto _).comp (ht0'.prodMk_nhds h2)
  have hFeq : ∀ n, F (0, z₁ n) = F (t n, z₂ n) := fun n => by
    simp only [hF_def, hΦ0]; exact heq n
  have hab' : e a = e b := by
    have := tendsto_nhds_unique (by simpa only [hFeq] using hlimL) hlimR
    simpa [hF_def, hΦ0] using this
  have hab'' : a = b := hinj ha (hKL hb) hab'
  subst hab''
  -- local injectivity of `F` at `(0, a)`
  have hstrict : HasStrictFDerivAt F (fderiv ℝ F (0, a)) (0, a) :=
    hF.contDiffAt.hasStrictFDerivAt one_ne_zero
  obtain ⟨r, hr, hsinj⟩ := FiniteEnergyPlane.injOn_ball_of_hasStrictFDerivAt hstrict (hD a hb)
  have hs : Metric.ball ((0 : ℝ), a) r ∈ 𝓝 ((0 : ℝ), a) := Metric.ball_mem_nhds _ hr
  have hev1 : ∀ᶠ n in atTop, ((0 : ℝ), z₁ (φ n)) ∈ Metric.ball ((0 : ℝ), a) r :=
    (tendsto_const_nhds.prodMk_nhds h1) hs
  have hev2 : ∀ᶠ n in atTop, (t (φ n), z₂ (φ n)) ∈ Metric.ball ((0 : ℝ), a) r := (ht0'.prodMk_nhds h2) hs
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have := hsinj hn1 hn2 (hFeq (φ n))
  exact hne (φ n) (congrArg Prod.snd this)

end FlowCalculus

open FlowCalculus

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (hΦ : ContDiff ℝ 1 (fun p : ℝ × E => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (e : ℂ → E) (he : ContDiff ℝ 1 e) (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ L) (hinj : Set.InjOn e L)
    (hD : ∀ z ∈ K, Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 (e p.2)) (0, z))) :
    ∃ δ > 0, ∀ z₁ ∈ L, ∀ z₂ ∈ K, ∀ t : ℝ, |t| < δ → e z₁ = Φ t (e z₂) → z₁ = z₂ :=
  FlowCalculus.eq_of_apply_eq_flow_apply_aux Φ hΦ hΦ0 e he K L hK hL hKL hinj hD
