-- Prove2me | solution 1 for WeilConjectures.CurveTrace.altTrace_eq_of_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:11:43.126713+00:00
-- url     : https://prove2.me/submissions/21766926-19c3-4d31-8224-053ffbd2978c

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Theorems.hex_f2.hex_6f.Thm_WeilConjectures_CurveTrace_finsum_negOnePow_telescope
set_option autoImplicit false

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded {C : CochainComplex (ModuleCat R) ℤ} (hC : WeilConjectures.CurveTrace.IsBounded C)
    {M : Type*} [AddCommMonoid M] (f : ℤ → M) (hf : ∀ n, Subsingleton (C.X n) → f n = 0) :
    f.HasFiniteSupport := by
  obtain ⟨S, hS⟩ := hC
  refine S.finite_toSet.subset fun n hn ↦ ?_
  by_contra h
  exact hn (hf n (hS n h))

variable {C D : CochainComplex (ModuleCat R) ℤ}

lemma _root_.WeilConjectures.CurveTrace.hsTrace_of_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) : WeilConjectures.CurveTrace.hsTrace f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, WeilConjectures.CurveTrace.hsTrace_zero]

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_degTrace (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C) :
    (fun n ↦ (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n).HasFiniteSupport :=
  WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded hC _ fun n h ↦ by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.hsTrace_of_subsingleton (M := C.X n), smul_zero]

theorem _root_.solution (hC : WeilConjectures.CurveTrace.IsBounded C) {φ ψ : C ⟶ C} (h : Homotopy φ ψ) :
    WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace ψ := by
  let u : ℤ → ℤ → WeilConjectures.CurveTrace.TraceQuot (R := R) := fun m j ↦
    WeilConjectures.CurveTrace.hsTrace ((h.hom j m).hom.comp (C.d m j).hom)
  have hu : (fun n ↦ u n (n + 1)).HasFiniteSupport :=
    WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded hC _ fun n hsub ↦
      WeilConjectures.CurveTrace.hsTrace_of_subsingleton (M := C.X n) _
  have hn : ∀ n : ℤ, WeilConjectures.CurveTrace.degTrace φ n = WeilConjectures.CurveTrace.degTrace ψ n + (u (n - 1) n + u n (n + 1)) := fun n ↦ by
    have hc := congrArg ModuleCat.Hom.hom (h.comm n)
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (n - 1) n from sub_add_cancel n 1),
      ModuleCat.hom_add, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp] at hc
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.degTrace, hc, WeilConjectures.CurveTrace.hsTrace_add, WeilConjectures.CurveTrace.hsTrace_add]
    have hswap : WeilConjectures.CurveTrace.hsTrace ((C.d (n - 1) n).hom.comp (h.hom n (n - 1)).hom) = u (n - 1) n :=
      WeilConjectures.CurveTrace.hsTrace_comp_comm (h.hom n (n - 1)).hom (C.d (n - 1) n).hom
    rw [hswap]
    abel
  have key : ∀ n : ℤ,
      (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n - (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace ψ n =
        (n.negOnePow : ℤ) • (u (n - 1) n + u n (n + 1)) := fun n ↦ by
    rw [← smul_sub, hn n, add_sub_cancel_left]
  rw [← sub_eq_zero, WeilConjectures.CurveTrace.altTrace, WeilConjectures.CurveTrace.altTrace,
    ← finsum_sub_distrib (WeilConjectures.CurveTrace.hasFiniteSupport_degTrace hC φ) (WeilConjectures.CurveTrace.hasFiniteSupport_degTrace hC ψ),
    finsum_congr key]
  exact WeilConjectures.CurveTrace.finsum_negOnePow_telescope u hu

section Additivity

end Additivity

end WeilConjectures.CurveTrace

end

end
