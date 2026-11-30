-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteList_multiIndexList
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:52.835412+00:00
-- url     : https://prove2.me/submissions/64020607-22df-4342-b499-0276dd26eaa3

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
private theorem coordDeriv_updateInvariant {i j : ι} (hij : i ≠ j)
    {f : (ι → ℝ) → ℝ} (hf : UpdateInvariant i f) :
    UpdateInvariant i (coordDeriv j f) := by
  classical
  intro g x
  unfold coordDeriv
  have hfun : (fun y => f (Function.update (Function.update g i x) j y)) =
      (fun y => f (Function.update g j y)) := by
    funext y
    rw [Function.update_comm hij x y g, hf (Function.update g j y) x]
  rw [hfun]
  simp [Function.update_of_ne hij.symm]
omit [Fintype ι] in
private theorem creation_updateInvariant {i j : ι} (hij : i ≠ j)
    {f : (ι → ℝ) → ℝ} (hf : UpdateInvariant i f) :
    UpdateInvariant i (creation j f) := by
  classical
  intro g x
  simp [creation, hf g x, coordDeriv_updateInvariant hij hf g x,
    Function.update_of_ne hij.symm]
omit [Fintype ι] in
private theorem hermiteList_updateInvariant (i : ι) (l : List ι)
    (hi : i ∉ l) : UpdateInvariant i (hermiteList l) := by
  induction l with
  | nil => intro g x; rfl
  | cons j l ih =>
      simp only [List.mem_cons, not_or] at hi
      exact creation_updateInvariant hi.1 (ih hi.2)
omit [Fintype ι] in
private theorem creation_aeval_mul_invariant (i : ι) (p : Polynomial ℤ)
    (q : (ι → ℝ) → ℝ) (hq : UpdateInvariant i q) (g : ι → ℝ) :
    creation i (fun h => Polynomial.aeval (h i) p * q h) g =
      (g i * Polynomial.aeval (g i) p -
        Polynomial.aeval (g i) (Polynomial.derivative p)) * q g := by
  classical
  have hfun : (fun x => Polynomial.aeval x p * q (Function.update g i x)) =
      (fun x => Polynomial.aeval x p * q g) := by
    funext x
    rw [hq g x]
  simp [creation, coordDeriv, hfun, Polynomial.deriv_aeval]
  ring
omit [Fintype ι] in
private theorem hermiteList_replicate_append (i : ι) (n : ℕ) (l : List ι)
    (hi : i ∉ l) (g : ι → ℝ) :
    hermiteList (List.replicate n i ++ l) g =
      Polynomial.aeval (g i) (Polynomial.hermite n) * hermiteList l g := by
  induction n generalizing g with
  | zero => simp [Polynomial.hermite_zero]
  | succ n ih =>
      change creation i (hermiteList (List.replicate n i ++ l)) g = _
      have hfun : hermiteList (List.replicate n i ++ l) =
          fun h => Polynomial.aeval (h i) (Polynomial.hermite n) * hermiteList l h := by
        funext h
        exact ih h
      rw [hfun, creation_aeval_mul_invariant i (Polynomial.hermite n)
        (hermiteList l) (hermiteList_updateInvariant i l hi) g,
        Polynomial.hermite_succ]
      simp [Polynomial.aeval_X, sub_mul]
omit [Fintype ι] in
private theorem hermiteList_flatMap_replicate (α : ι → ℕ) (l : List ι)
    (hl : l.Nodup) (g : ι → ℝ) :
    hermiteList (l.flatMap (fun i => List.replicate (α i) i)) g =
      (l.map (fun i => Polynomial.aeval (g i) (Polynomial.hermite (α i)))).prod := by
  induction l generalizing g with
  | nil => simp [hermiteList]
  | cons i l ih =>
      obtain ⟨hil, hnodup⟩ := List.nodup_cons.mp hl
      have hnot : i ∉ l.flatMap (fun j => List.replicate (α j) j) := by
        intro h
        obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp h
        have heq : i = j := (List.mem_replicate.mp hij).2
        exact hil (heq ▸ hj)
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
      rw [hermiteList_replicate_append i (α i)
        (l.flatMap (fun j => List.replicate (α j) j)) hnot g,
        ih hnodup g]
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ) :
    hermiteList (multiIndexList α) = hermiteMulti α := by
  classical
  funext g
  unfold hermiteMulti multiIndexList
  rw [hermiteList_flatMap_replicate α Finset.univ.toList
    (Finset.nodup_toList Finset.univ)]
  simp
end SYK.GaussianChaos
