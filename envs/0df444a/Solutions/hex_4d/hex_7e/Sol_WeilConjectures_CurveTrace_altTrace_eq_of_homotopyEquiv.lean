-- Prove2me | solution 1 for WeilConjectures.CurveTrace.altTrace_eq_of_homotopyEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:33:49.951096+00:00
-- url     : https://prove2.me/submissions/554bd922-37dc-4f6e-bdda-eb281c56bf47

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
import Theorems.hex_61.hex_86.Thm_WeilConjectures_CurveTrace_altTrace_eq_of_homotopy
set_option autoImplicit false

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

variable {C D : CochainComplex (ModuleCat R) ℤ}

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

variable [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]

theorem _root_.WeilConjectures.CurveTrace.altTrace_comp_comm (f : C ⟶ D) (g : D ⟶ C) : WeilConjectures.CurveTrace.altTrace (f ≫ g) = WeilConjectures.CurveTrace.altTrace (g ≫ f) :=
  finsum_congr fun n ↦ by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.degTrace, comp_f, comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp]
    congr 1
    exact WeilConjectures.CurveTrace.hsTrace_comp_comm (f.f n).hom (g.f n).hom

theorem _root_.solution (e : HomotopyEquiv C D) {φ : C ⟶ C} {ψ : D ⟶ D}
    (h : Homotopy (e.hom ≫ ψ) (φ ≫ e.hom)) (hC : WeilConjectures.CurveTrace.IsBounded C) (hD : WeilConjectures.CurveTrace.IsBounded D) :
    WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace ψ := by
  have h1 : WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace (φ ≫ e.hom ≫ e.inv) :=
    (WeilConjectures.CurveTrace.altTrace_eq_of_homotopy hC
      ((e.homotopyHomInvId.compLeft φ).trans (Homotopy.ofEq (by simp)))).symm
  have h2 : WeilConjectures.CurveTrace.altTrace (φ ≫ e.hom ≫ e.inv) = WeilConjectures.CurveTrace.altTrace (e.hom ≫ ψ ≫ e.inv) :=
    (WeilConjectures.CurveTrace.altTrace_eq_of_homotopy hC
      ((h.compRight e.inv).trans (Homotopy.ofEq (by simp [Category.assoc])))).symm
  have h3 : WeilConjectures.CurveTrace.altTrace (e.hom ≫ ψ ≫ e.inv) = WeilConjectures.CurveTrace.altTrace (ψ ≫ e.inv ≫ e.hom) :=
    WeilConjectures.CurveTrace.altTrace_comp_comm e.hom (ψ ≫ e.inv)
  have h4 : WeilConjectures.CurveTrace.altTrace (ψ ≫ e.inv ≫ e.hom) = WeilConjectures.CurveTrace.altTrace ψ :=
    WeilConjectures.CurveTrace.altTrace_eq_of_homotopy hD
      ((e.homotopyInvHomId.compLeft ψ).trans (Homotopy.ofEq (by simp)))
  rw [h1, h2, h3, h4]

section Additivity

end Additivity

end WeilConjectures.CurveTrace

end

end
