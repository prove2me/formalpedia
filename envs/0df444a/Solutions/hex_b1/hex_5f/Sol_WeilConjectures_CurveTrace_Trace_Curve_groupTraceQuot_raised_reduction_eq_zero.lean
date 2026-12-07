-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.groupTraceQuot_raised_reduction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:10:17.991638+00:00
-- url     : https://prove2.me/submissions/3de41919-511f-46e7-b56e-3af91dd27e7d

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_1e.hex_0b.Def_WeilConjectures_CurveTrace_PerfectGroupTraceClassReduction
import Definitions.hex_8b.hex_b8.Def_WeilConjectures_CurveTrace_PerfectGroupTraceClassSeparation
import Definitions.hex_42.hex_31.Def_WeilConjectures_CurveTrace_PerfectGroupTraceClasses
import Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
import Definitions.hex_4d.hex_b8.Def_WeilConjectures_CurveTrace_TraceCurveCancellation
import Theorems.hex_2e.hex_04.Thm_WeilConjectures_CurveTrace_Trace_Curve_zmod_raised_reduction_eq_zero
set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.CurveTrace.GroupTraceClasses

variable (k G : Type*) [CommRing k] [Group G]

theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.traceQuotMk_single_conjugate (g h : G) (r : k) :
    WeilConjectures.CurveTrace.traceQuotMk (MonoidAlgebra.single (h * g * h⁻¹) r) =
      WeilConjectures.CurveTrace.traceQuotMk (MonoidAlgebra.single g r) := by
  have e := WeilConjectures.CurveTrace.traceQuotMk_mul_comm (MonoidAlgebra.single h (1 : k))
    (MonoidAlgebra.single (g * h⁻¹) r)
  simpa only [MonoidAlgebra.single_mul_single, one_mul, mul_one,
    ← mul_assoc, inv_mul_cancel_right] using e

theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.traceQuotMk_single_isConj {g h : G} (e : IsConj g h) (r : k) :
    WeilConjectures.CurveTrace.traceQuotMk (MonoidAlgebra.single g r) = WeilConjectures.CurveTrace.traceQuotMk (MonoidAlgebra.single h r) := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp e
  exact (WeilConjectures.CurveTrace.GroupTraceClasses.traceQuotMk_single_conjugate k G g a r).symm

theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.representative_spec (c : ConjClasses G) :
    ConjClasses.mk (WeilConjectures.CurveTrace.GroupTraceClasses.representative G c) = c := Classical.choose_spec (ConjClasses.exists_rep c)

@[simp] theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses_single (c : ConjClasses G) (r : k) :
    WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses k G (MonoidAlgebra.single c r) =
      WeilConjectures.CurveTrace.traceQuotMk (MonoidAlgebra.single (WeilConjectures.CurveTrace.GroupTraceClasses.representative G c) r) := by
  simp [WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses, MonoidAlgebra.singleAddHom]

theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses_classMap (a : MonoidAlgebra k G) :
    WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses k G (WeilConjectures.CurveTrace.GroupTraceClasses.classMap k G a) = WeilConjectures.CurveTrace.traceQuotMk a := by
  have e : (WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses k G).comp (WeilConjectures.CurveTrace.GroupTraceClasses.classMap k G).toAddMonoidHom = WeilConjectures.CurveTrace.traceQuotMk := by
    apply MonoidAlgebra.addMonoidHom_ext
    intro g r
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      WeilConjectures.CurveTrace.GroupTraceClasses.classMap_single, WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses_single]
    exact WeilConjectures.CurveTrace.GroupTraceClasses.traceQuotMk_single_isConj k G
      (ConjClasses.mk_eq_mk_iff_isConj.mp (WeilConjectures.CurveTrace.GroupTraceClasses.representative_spec G (ConjClasses.mk g))) r
  exact DFunLike.congr_fun e a

theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap_injective : Function.Injective (WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap k G) := by
  apply Function.LeftInverse.injective (f := WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap k G) (g := WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses k G)
  intro x
  induction x using Quotient.inductionOn with
  | h a => exact WeilConjectures.CurveTrace.GroupTraceClasses.rebuildClasses_classMap k G a

end WeilConjectures.CurveTrace.GroupTraceClasses

end

end

section

noncomputable section

namespace WeilConjectures.CurveTrace.GroupTraceClasses

variable {R S : Type*} [CommRing R] [CommRing S] (G : Type*) [Group G] (δ : R →+* S)

theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.classMap_mapRingHom (a : MonoidAlgebra R G) :
    WeilConjectures.CurveTrace.GroupTraceClasses.classMap S G (MonoidAlgebra.mapRingHom G δ a) =
      WeilConjectures.CurveTrace.GroupTraceClasses.coefficientChangeClasses G δ (WeilConjectures.CurveTrace.GroupTraceClasses.classMap R G a) := by
  have e : (WeilConjectures.CurveTrace.GroupTraceClasses.classMap S G).toAddMonoidHom.comp (MonoidAlgebra.mapRingHom G δ).toAddMonoidHom =
      (WeilConjectures.CurveTrace.GroupTraceClasses.coefficientChangeClasses G δ).comp (WeilConjectures.CurveTrace.GroupTraceClasses.classMap R G).toAddMonoidHom := by
    apply MonoidAlgebra.addMonoidHom_ext
    intro g r
    change WeilConjectures.CurveTrace.GroupTraceClasses.classMap S G (MonoidAlgebra.mapRingHom G δ (MonoidAlgebra.single g r)) =
      WeilConjectures.CurveTrace.GroupTraceClasses.coefficientChangeClasses G δ (WeilConjectures.CurveTrace.GroupTraceClasses.classMap R G (MonoidAlgebra.single g r))
    rw [MonoidAlgebra.mapRingHom_single, WeilConjectures.CurveTrace.GroupTraceClasses.classMap_single, WeilConjectures.CurveTrace.GroupTraceClasses.classMap_single]
    exact (MonoidAlgebra.map_single δ.toAddMonoidHom r (ConjClasses.mk g)).symm
  exact DFunLike.congr_fun e a

theorem _root_.WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap_traceQuotMap (x : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra R G)) :
    WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap S G (WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G δ) x) =
      WeilConjectures.CurveTrace.GroupTraceClasses.coefficientChangeClasses G δ (WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap R G x) := by
  induction x using Quotient.inductionOn with
  | h a => exact WeilConjectures.CurveTrace.GroupTraceClasses.classMap_mapRingHom G δ a

end WeilConjectures.CurveTrace.GroupTraceClasses

end

end

section

noncomputable section

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

theorem _root_.solution
    (p d n : ℕ) [Fact p.Prime] [NeZero n] (hd : d ≠ 0) (hn : n.Coprime p)
    (H : Type) [Group H]
    (x : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra (ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n)) H))
    (hx : d • x = 0) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom H
      (ZMod.castHom (dvd_mul_right n (ordCompl[p] d)) (ZMod n))) x = 0 := by
  apply WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap_injective (ZMod n) H
  rw [map_zero, WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap_traceQuotMap]
  ext c
  change ZMod.castHom (dvd_mul_right n (ordCompl[p] d)) (ZMod n)
    ((WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap (ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n)) H x).coeff c) = 0
  apply WeilConjectures.CurveTrace.Trace.Curve.zmod_raised_reduction_eq_zero p d n hd hn
  let f : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra (ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n)) H) →+
      ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n) :=
    (Finsupp.applyAddHom c).comp (MonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp
      (WeilConjectures.CurveTrace.GroupTraceClasses.quotientClassMap (ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n)) H))
  have e := congrArg f hx
  change d • f x = 0
  simpa only [map_nsmul, map_zero] using e

end WeilConjectures.CurveTrace.Trace.Curve

end

end
