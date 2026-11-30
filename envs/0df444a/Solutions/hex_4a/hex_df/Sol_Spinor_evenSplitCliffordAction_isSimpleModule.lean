-- Prove2me | solution 1 for Spinor.evenSplitCliffordAction_isSimpleModule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:46.133286+00:00
-- url     : https://prove2.me/submissions/dd0f5827-1ad8-4b06-bfe3-54ef910a6a2e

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
theorem _root_.solution (W : Submodule K V) :
    letI := evenSplitCliffordModule (K := K) W
    IsSimpleModule (CliffordAlgebra.even (QuadraticForm.dualProd K W))
      (evenExteriorSubmodule (K := K) W) := by
  classical
  letI := evenSplitCliffordModule (K := K) W
  let hone : evenExteriorSubmodule (K := K) W := ⟨1, by
    refine (mem_evenExteriorSubmodule_of_mem_exteriorPower (K := K) (W := W)
      (n := 0) (x := (1 : IsotropicExteriorModel (K := K) W))) ?_ (by simp)
    change (1 : IsotropicExteriorModel (K := K) W) ∈
      (LinearMap.range (ExteriorAlgebra.ι K : W →ₗ[K] IsotropicExteriorModel (K := K) W) ^ 0)
    simp
  ⟩
  have hone_ne : hone ≠ 0 := by
    intro h
    have h' : (hone : IsotropicExteriorModel (K := K) W) = 0 := congrArg Subtype.val h
    exact one_ne_zero h'
  letI : Nontrivial (evenExteriorSubmodule (K := K) W) := ⟨⟨0, hone, fun h => hone_ne h.symm⟩⟩
  have hsimpleFull := splitCliffordAction_isSimpleModule (K := K) (W := W)
  have hsurjFull :=
    (isSimpleModule_iff_toSpanSingleton_surjective
      (R := CliffordAlgebra (QuadraticForm.dualProd K W))
      (M := IsotropicExteriorModel (K := K) W)).mp hsimpleFull
  refine
    (isSimpleModule_iff_toSpanSingleton_surjective
      (R := CliffordAlgebra.even (QuadraticForm.dualProd K W))
      (M := evenExteriorSubmodule (K := K) W)).mpr ?_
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
  have hEven :
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
        evenExteriorSubmodule (K := K) W :=
    splitCliffordAction_mem_evenExteriorSubmodule (K := K) (W := W) aEven.2 x.2
  have hOdd :
      splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
        oddExteriorSubmodule (K := K) W :=
    splitCliffordAction_mem_oddExteriorSubmodule_of_odd (K := K) (W := W)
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
  have huv0' : y = u ∧ (0 : oddExteriorSubmodule (K := K) W) = v := by
    simpa using huniqY y 0 (by simp)
  have huv0 : u = y ∧ v = 0 := ⟨huv0'.1.symm, huv0'.2.symm⟩
  have huvs :
      (⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hEven⟩ : evenExteriorSubmodule (K := K) W) = u ∧
        (⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hOdd⟩ : oddExteriorSubmodule (K := K) W) = v := by
    exact huniqY
      ⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
        hEven⟩
      ⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
        hOdd⟩
      hsum
  have hAct :
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
        y := by
    exact congrArg Subtype.val (huvs.1.trans huv0.1)
  refine ⟨aEven, ?_⟩
  simpa [LinearMap.toSpanSingleton_apply, evenSplitClifford_smul_def] using (Subtype.ext hAct)
end Spinor
