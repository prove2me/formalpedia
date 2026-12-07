-- Prove2me | solution 1 for WeilConjectures.CurveTrace.altTrace_eq_freeHomology_zero_one_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:55:17.539408+00:00
-- url     : https://prove2.me/submissions/a4862786-ff88-4370-9c52-06756fc2204f

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_ee.hex_df.Def_WeilConjectures_CurveTrace_PerfectFree
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Theorems.hex_15.hex_29.Thm_WeilConjectures_CurveTrace_altTrace_eq_projectiveHomology
set_option autoImplicit false

section

noncomputable section

open LinearMap Finsupp Module

namespace WeilConjectures.CurveTrace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma _root_.WeilConjectures.CurveTrace.DualBasis.rawTrace_ofBasis {ι : Type*} [Fintype ι] (b : Basis ι R M) (f : M →ₗ[R] M) :
    (WeilConjectures.CurveTrace.DualBasis.ofBasis b).rawTrace f = ∑ i, b.coord i (f (b i)) := rfl


theorem _root_.WeilConjectures.CurveTrace.hsTrace_eq_linearMap_trace [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace f) = LinearMap.trace R M f := by
  classical
  let b := Module.Free.chooseBasis R M
  have hraw : (WeilConjectures.CurveTrace.DualBasis.ofBasis b).rawTrace f = LinearMap.trace R M f := by
    rw [WeilConjectures.CurveTrace.DualBasis.rawTrace_ofBasis, LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
    simp_rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Basis.coord_apply]
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis (WeilConjectures.CurveTrace.DualBasis.ofBasis b), WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.traceQuotAddEquiv_mk, hraw]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] (C : CochainComplex (ModuleCat R) ℤ)
  [∀ q, Module.Projective R (C.X q)] [∀ q, Module.Finite R (C.X q)]
  [∀ q, Module.Free R (C.homology q)] [∀ q, Module.Finite R (C.homology q)]

theorem _root_.WeilConjectures.CurveTrace.altTrace_eq_freeHomology (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace φ) =
      ∑ᶠ q : ℤ, (q.negOnePow : ℤ) • LinearMap.trace R (C.homology q) (homologyMap φ q).hom := by
  rw [WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology C hC φ, AddEquiv.map_finsum]
  apply finsum_congr
  intro q
  rw [map_zsmul, WeilConjectures.CurveTrace.hsTrace_eq_linearMap_trace]

theorem _root_.solution (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C)
    (hz : ∀ q : ℤ, q < 0 ∨ 2 < q → Subsingleton (C.homology q)) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace φ) =
      LinearMap.trace R (C.homology 0) (homologyMap φ 0).hom -
        LinearMap.trace R (C.homology 1) (homologyMap φ 1).hom +
          LinearMap.trace R (C.homology 2) (homologyMap φ 2).hom := by
  classical
  rw [WeilConjectures.CurveTrace.altTrace_eq_freeHomology C hC φ]
  have hs : Function.support (fun q : ℤ => (q.negOnePow : ℤ) •
      LinearMap.trace R (C.homology q) (homologyMap φ q).hom) ⊆
      (↑({0, 1, 2} : Finset ℤ) : Set ℤ) := by
    intro q hq
    by_contra h
    have hq' : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by simpa using h
    haveI := hz q (by omega)
    have hm : (homologyMap φ q).hom = 0 := LinearMap.ext (fun _ => Subsingleton.elim _ _)
    exact hq (by simp [hm])
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp [Int.negOnePow_succ, sub_eq_add_neg, add_assoc]

end WeilConjectures.CurveTrace

end

end
