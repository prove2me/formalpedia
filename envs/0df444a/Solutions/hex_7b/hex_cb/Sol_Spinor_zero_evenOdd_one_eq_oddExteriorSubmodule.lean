-- Prove2me | solution 1 for Spinor.zero_evenOdd_one_eq_oddExteriorSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:44.62265+00:00
-- url     : https://prove2.me/submissions/50ee18a3-7bc9-4f0a-82aa-014b59dc6206

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


section
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
section ZeroFormChosenModel
variable {K : Type uR} [Field K]
variable {V : Type uM} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Submodule K V)
omit [FiniteDimensional K V] in
private theorem exteriorPower_le_zero_evenOdd_one_of_odd {n : ℕ} (hn : ¬ Even n) :
    (⋀[K]^n W : Submodule K (IsotropicExteriorModel (K := K) W)) ≤
      CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 1 := by
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hn
  intro x hx
  have hx' :
      x ∈ (LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm K W))) ^ (2 * m + 1) := by
    simpa [ExteriorAlgebra.exteriorPower] using hx
  have hz : (((2 * m + 1 : ℕ) : ZMod 2)) = 1 := by
    have hz' : (((2 * m + 1 : ℕ) : ZMod 2)) = (((1 : ℕ) : ZMod 2)) := by
      rw [ZMod.natCast_eq_natCast_iff']
      simp
    simpa using hz'
  exact Submodule.mem_iSup_of_mem ⟨2 * m + 1, hz⟩ hx'
omit [FiniteDimensional K V] in
private theorem zero_evenOdd_one_le_oddExteriorSubmodule :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 1 ≤ oddExteriorSubmodule (K := K) W := by
  intro x hx
  induction x, hx using CliffordAlgebra.odd_induction with
  | ι m =>
      exact mem_oddExteriorSubmodule_of_mem_exteriorPower (K := K) (W := W)
        (n := 1) (x := ExteriorAlgebra.ι K m)
        (by simp [pow_one])
        (by simp)
  | add x y hx hy ihx ihy =>
      exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
      have heven : (ExteriorAlgebra.ι K m₂) * x ∈ evenExteriorSubmodule (K := K) W := by
        simpa [wedgeAction_apply] using
          wedgeAction_mem_evenExteriorSubmodule (K := K) (W := W) m₂ ih
      have hodd :
          (ExteriorAlgebra.ι K m₁) * ((ExteriorAlgebra.ι K m₂) * x) ∈
            oddExteriorSubmodule (K := K) W := by
        simpa [wedgeAction_apply] using
          wedgeAction_mem_oddExteriorSubmodule (K := K) (W := W) m₁ heven
      simpa [mul_assoc] using hodd
omit [FiniteDimensional K V] in
private theorem oddExteriorSubmodule_le_zero_evenOdd_one :
    oddExteriorSubmodule (K := K) W ≤ CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 1 := by
  classical
  intro x hx
  have hxsum :
      x = Finset.sum (exteriorDecompose (K := K) W x).support
        (fun i =>
          (((exteriorDecompose (K := K) W x) i : ⋀[K]^i W) :
            IsotropicExteriorModel (K := K) W)) := by
    simpa using (DirectSum.sum_support_decompose (fun i : ℕ => ⋀[K]^i W) x).symm
  rw [hxsum]
  refine Submodule.sum_mem _ ?_
  intro i hi
  have hne : exteriorDecompose (K := K) W x i ≠ 0 := DFinsupp.mem_support_iff.mp hi
  have hi_odd : ¬ Even i := by
    intro hi_even
    exact hne (hx i hi_even)
  exact exteriorPower_le_zero_evenOdd_one_of_odd (K := K) (W := W) hi_odd
    (show ((((exteriorDecompose (K := K) W x) i : ⋀[K]^i W) :
        IsotropicExteriorModel (K := K) W)) ∈ ⋀[K]^i W from
      (exteriorDecompose (K := K) W x i).property)
variable [Invertible (2 : K)]
end ZeroFormChosenModel
end Spinor
end

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type uR} [Field K]
variable {V : Type uM} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Submodule K V)
omit [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 1 =
      oddExteriorSubmodule (K := K) W := by
  exact le_antisymm
    (zero_evenOdd_one_le_oddExteriorSubmodule (K := K) (W := W))
    (oddExteriorSubmodule_le_zero_evenOdd_one (K := K) (W := W))
end Spinor
