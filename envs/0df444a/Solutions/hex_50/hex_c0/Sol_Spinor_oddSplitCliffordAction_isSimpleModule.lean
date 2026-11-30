-- Prove2me | solution 1 for Spinor.oddSplitCliffordAction_isSimpleModule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:51.048599+00:00
-- url     : https://prove2.me/submissions/b3fa5799-c05e-4321-83da-b6e842bbb1d9

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_fd.hex_bb.Thm_Spinor_splitCliffordAction_isSimpleModule
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (W : Submodule K V)
    (hW : 0 < Module.finrank K W) :
    letI := oddSplitCliffordModule (K := K) W
    IsSimpleModule (CliffordAlgebra.even (QuadraticForm.dualProd K W))
      (oddExteriorSubmodule (K := K) W) := by
  classical
  letI := oddSplitCliffordModule (K := K) W
  let b := Module.finBasis K W
  let i : Fin (Module.finrank K W) := ⟨0, hW⟩
  let hodd : oddExteriorSubmodule (K := K) W := ⟨ExteriorAlgebra.ι K (b i), by
    refine (mem_oddExteriorSubmodule_of_mem_exteriorPower (K := K) (W := W)
      (n := 1) (x := ExteriorAlgebra.ι K (b i))) ?_ ?_
    · change ExteriorAlgebra.ι K (b i) ∈
        (LinearMap.range (ExteriorAlgebra.ι K : W →ₗ[K] IsotropicExteriorModel (K := K) W) ^ 1)
      rw [pow_one]
      exact
        LinearMap.mem_range_self
          (ExteriorAlgebra.ι K : W →ₗ[K] IsotropicExteriorModel (K := K) W) (b i)
    · simp
  ⟩
  have hodd_ne : hodd ≠ 0 := by
    intro h
    have h' : (hodd : IsotropicExteriorModel (K := K) W) = 0 := congrArg Subtype.val h
    exact b.ne_zero i ((ExteriorAlgebra.ι_eq_zero_iff (R := K) (x := b i)).mp h')
  letI : Nontrivial (oddExteriorSubmodule (K := K) W) := ⟨⟨0, hodd, fun h => hodd_ne h.symm⟩⟩
  have hsimpleFull := splitCliffordAction_isSimpleModule (K := K) (W := W)
  have hsurjFull :=
    (isSimpleModule_iff_toSpanSingleton_surjective
      (R := CliffordAlgebra (QuadraticForm.dualProd K W))
      (M := IsotropicExteriorModel (K := K) W)).mp hsimpleFull
  refine
    (isSimpleModule_iff_toSpanSingleton_surjective
      (R := CliffordAlgebra.even (QuadraticForm.dualProd K W))
      (M := oddExteriorSubmodule (K := K) W)).mpr ?_
  refine ⟨inferInstance, ?_⟩
  intro x hx y
  have hx' : (x : IsotropicExteriorModel (K := K) W) ≠ 0 := by
    intro h
    apply hx
    ext
    exact h
  obtain ⟨a, ha⟩ := hsurjFull.2 (x : IsotropicExteriorModel (K := K) W) hx'
    (y : IsotropicExteriorModel (K := K) W)
  have haAct :
      splitCliffordAction (K := K) W a x = y := by
    simpa [splitClifford_smul_def] using ha
  obtain ⟨aEven, aOdd, haDecomp, _⟩ := Submodule.existsUnique_add_of_isCompl
    (CliffordAlgebra.evenOdd_isCompl (Q := QuadraticForm.dualProd K W)) a
  have hOdd :
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
        oddExteriorSubmodule (K := K) W :=
    splitCliffordAction_mem_oddExteriorSubmodule (K := K) (W := W) aEven.2 x.2
  have hEven :
      splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
        evenExteriorSubmodule (K := K) W :=
    splitCliffordAction_mem_evenExteriorSubmodule_of_odd (K := K) (W := W)
      aOdd.2 x.2
  have hsum :
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
          splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
        y := by
    calc
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
          splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
        splitCliffordAction (K := K) W
          ((aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) +
            (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W))) x := by
            symm
            exact congrArg
              (fun f : Module.End K (IsotropicExteriorModel (K := K) W) => f x)
              ((splitCliffordAction (K := K) W).map_add
                (aEven : CliffordAlgebra (QuadraticForm.dualProd K W))
                (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)))
      _ = splitCliffordAction (K := K) W a x := by
            simpa using congrArg (fun z : CliffordAlgebra (QuadraticForm.dualProd K W) =>
              splitCliffordAction (K := K) W z x) haDecomp
      _ = y := haAct
  obtain ⟨u, v, _huv, huniqY⟩ := Submodule.existsUnique_add_of_isCompl
    (evenExteriorSubmodule_isCompl (K := K) (W := W)) (y : IsotropicExteriorModel (K := K) W)
  have huv0' : (0 : evenExteriorSubmodule (K := K) W) = u ∧ y = v := by
    simpa using huniqY 0 y (by simp)
  have huv0 : u = 0 ∧ v = y := ⟨huv0'.1.symm, huv0'.2.symm⟩
  have hsum' :
      splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
          splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
        y := by
    simpa [add_comm] using hsum
  have huvs :
      (⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hEven⟩ : evenExteriorSubmodule (K := K) W) = u ∧
        (⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hOdd⟩ : oddExteriorSubmodule (K := K) W) = v := by
    exact huniqY
      ⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
        hEven⟩
      ⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
        hOdd⟩
      hsum'
  have hAct :
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
        y := by
    exact congrArg Subtype.val (huvs.2.trans huv0.2)
  refine ⟨aEven, ?_⟩
  simpa [LinearMap.toSpanSingleton_apply, oddSplitClifford_smul_def] using (Subtype.ext hAct)
end Spinor
