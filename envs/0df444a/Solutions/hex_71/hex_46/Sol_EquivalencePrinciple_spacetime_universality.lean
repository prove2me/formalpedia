-- Prove2me | solution 1 for EquivalencePrinciple.spacetime_universality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:50.04705+00:00
-- url     : https://prove2.me/submissions/c872beae-c7e4-451d-a0ad-8c880bb22862

import Definitions.hex_ed.hex_6e.Def_EquivalencePrinciple
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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

private theorem smooth_metric_det (M : Sp → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j, ContDiff ℝ 2 (fun p => M p i j)) :
    ContDiff ℝ 2 (fun p => (M p).det) := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact hM (σ i) i

private theorem smooth_metric_inverse (S : Spacetime) (i j : Fin 4) :
    ContDiff ℝ 2 (fun p => S.ginv p i j) := by
  classical
  have hg : ∀ a b, ContDiff ℝ 2 (fun p => S.g p a b) :=
    fun a b => (contDiff_apply_apply ℝ ℝ a b).comp S.hg
  have hdet : ContDiff ℝ 2 (fun p => (Matrix.det (Matrix.of (S.g p)))) := smooth_metric_det (fun p => Matrix.of (S.g p)) hg
  have hnz : ∀ p, (Matrix.det (Matrix.of (S.g p))) ≠ 0 := fun p =>
    (Matrix.isUnit_det_of_left_inverse (S.hinv p)).ne_zero
  have hadj : ContDiff ℝ 2 (fun p => (Matrix.adjugate (Matrix.of (S.g p))) i j) := by
    simp only [Matrix.adjugate_apply]
    apply smooth_metric_det
    intro a b
    by_cases h : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simpa [Matrix.updateRow, Function.update, h] using hg a b
  have heq : (fun p => S.ginv p i j) =
      (fun p => (Matrix.det (Matrix.of (S.g p)))⁻¹ * (Matrix.adjugate (Matrix.of (S.g p))) i j) := by
    funext p
    rw [← Matrix.inv_eq_left_inv (S.hinv p), Matrix.inv_def, Ring.inverse_eq_inv]
    rfl
  rw [heq]
  exact (hdet.fun_inv hnz).mul hadj

private theorem smooth_christoffel (S : Spacetime) (k i j : Fin 4) :
    ContDiff ℝ 1 (fun p => Christoffel S p k i j) := by
  have hg : ∀ a b, ContDiff ℝ 2 (fun p => S.g p a b) :=
    fun a b => (contDiff_apply_apply ℝ ℝ a b).comp S.hg
  have hd : ∀ a b c, ContDiff ℝ 1
      (fun p => fderiv ℝ (fun q => S.g q a b) p (stdBasis c)) := by
    intro a b c
    exact ((hg a b).fderiv_right (by norm_num)).clm_apply contDiff_const
  unfold Christoffel
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro l _
  exact ((smooth_metric_inverse S k l).of_le (by norm_num)).mul
    (((hd j l i).add (hd i l j)).sub (hd i j l))

theorem solution (S : Spacetime) (γ δ : ℝ → Sp)
    (hγ : IsFreelyFalling S γ) (hδ : IsFreelyFalling S δ)
    (t₀ : ℝ) (hpos : γ t₀ = δ t₀) (hvel : deriv γ t₀ = deriv δ t₀) :
    ∀ t : ℝ, γ t = δ t := by
  let F : (Sp × Sp) → (Sp × Sp) := fun z =>
    (z.2, fun k => -∑ i : Fin 4, ∑ j : Fin 4,
      Christoffel S z.1 k i j * z.2 i * z.2 j)
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_snd.prodMk
    apply contDiff_pi.2
    intro k
    apply ContDiff.neg
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact (((smooth_christoffel S k i j).comp contDiff_fst).mul
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).mul
      ((contDiff_apply ℝ ℝ j).comp contDiff_snd)
  let f : ℝ → Sp × Sp := fun t => (γ t, deriv γ t)
  let g : ℝ → Sp × Sp := fun t => (δ t, deriv δ t)
  have hf : ∀ t, HasDerivAt f (F (f t)) t := by
    intro t
    have h1 := (hγ.1.differentiable (by norm_num)).differentiableAt (x := t) |>.hasDerivAt
    have h2 := hγ.1.differentiable_deriv_two.differentiableAt (x := t) |>.hasDerivAt
    simpa only [f, F, hγ.2 t] using h1.prodMk h2
  have hg : ∀ t, HasDerivAt g (F (g t)) t := by
    intro t
    have h1 := (hδ.1.differentiable (by norm_num)).differentiableAt (x := t) |>.hasDerivAt
    have h2 := hδ.1.differentiable_deriv_two.differentiableAt (x := t) |>.hasDerivAt
    simpa only [g, F, hδ.2 t] using h1.prodMk h2
  have h0 : f t₀ = g t₀ := Prod.ext hpos hvel
  intro t
  exact congrArg Prod.fst (ode_unique_C1 F hF f g hf hg t₀ h0 t)
