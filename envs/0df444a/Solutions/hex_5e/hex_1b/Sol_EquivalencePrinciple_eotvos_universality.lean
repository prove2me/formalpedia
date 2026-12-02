-- Prove2me | solution 1 for EquivalencePrinciple.eotvos_universality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:36.936424+00:00
-- url     : https://prove2.me/submissions/4682c0d5-0597-4d17-ae61-79f5f8b9dff9

import Definitions.hex_ed.hex_6e.Def_EquivalencePrinciple
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open EquivalencePrinciple
open scoped Topology

private theorem ode_unique_C1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (hF : ContDiff ℝ 1 F) (f g : ℝ → E)
    (hf : ∀ t, HasDerivAt f (F (f t)) t)
    (hg : ∀ t, HasDerivAt g (F (g t)) t)
    (t₀ : ℝ) (heq : f t₀ = g t₀) : ∀ t, f t = g t := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 (fun t => (hf t).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.2 (fun t => (hg t).continuousAt)
  have hc : IsClosed {t | f t = g t} := isClosed_eq hfc hgc
  have ho : IsOpen {t | f t = g t} := by
    apply isOpen_iff_mem_nhds.2
    intro t ht
    change f t = g t at ht
    obtain ⟨K, s, hs, hFs⟩ := (hF.contDiffAt (x := f t)).exists_lipschitzOnWith
    have hfs : ∀ᶠ u in 𝓝 t, f u ∈ s := hfc.continuousAt hs
    have hgs : ∀ᶠ u in 𝓝 t, g u ∈ s := by
      apply hgc.continuousAt
      simpa only [ht] using hs
    exact ODE_solution_unique_of_eventually
      (v := fun _ x => F x) (s := fun _ => s)
      (Filter.Eventually.of_forall (fun _ => hFs))
      (hfs.mono (fun u hu => ⟨hf u, hu⟩))
      (hgs.mono (fun u hu => ⟨hg u, hu⟩)) ht
  have hall : {t | f t = g t} = Set.univ :=
    (show IsClopen {t | f t = g t} from ⟨hc, ho⟩).eq_univ ⟨t₀, heq⟩
  intro t
  have : t ∈ {u | f u = g u} := by rw [hall]; trivial
  exact this

theorem solution (G : Vec3 → Vec3) (hG : IsGravField G)
    (A B : FallingBody G) (t₀ : ℝ) (hratio : A.mg / A.mi = B.mg / B.mi)
    (hlaunch : SameLaunch A B t₀) : ∀ t : ℝ, A.x t = B.x t := by
  let F : (Vec3 × Vec3) → (Vec3 × Vec3) :=
    fun z => (z.2, (A.mg / A.mi) • G z.1)
  have hF : ContDiff ℝ 1 F :=
    contDiff_snd.prodMk (ContDiff.const_smul _ ((show ContDiff ℝ 1 G from hG).comp contDiff_fst))
  let f : ℝ → Vec3 × Vec3 := fun t => (A.x t, deriv A.x t)
  let g : ℝ → Vec3 × Vec3 := fun t => (B.x t, deriv B.x t)
  have hf : ∀ t, HasDerivAt f (F (f t)) t := by
    intro t
    have h1 := (A.hx.differentiable (by norm_num)).differentiableAt (x := t) |>.hasDerivAt
    have h2 := A.hx.differentiable_deriv_two.differentiableAt (x := t) |>.hasDerivAt
    simpa only [f, F, A.law t] using h1.prodMk h2
  have hg : ∀ t, HasDerivAt g (F (g t)) t := by
    intro t
    have h1 := (B.hx.differentiable (by norm_num)).differentiableAt (x := t) |>.hasDerivAt
    have h2 := B.hx.differentiable_deriv_two.differentiableAt (x := t) |>.hasDerivAt
    simpa only [g, F, B.law t, hratio] using h1.prodMk h2
  have h0 : f t₀ = g t₀ := Prod.ext hlaunch.1 hlaunch.2
  intro t
  exact congrArg Prod.fst (ode_unique_C1 F hF f g hf hg t₀ h0 t)
