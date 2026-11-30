-- Prove2me | solution 1 for Spinor.zero_evenOdd_zero_eq_evenExteriorSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:43.120515+00:00
-- url     : https://prove2.me/submissions/ecd75b69-5c41-4293-8166-3c6ff3ca9eb1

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
private theorem exteriorPower_le_zero_evenOdd_zero_of_even {n : ℕ} (hn : Even n) :
    (⋀[K]^n W : Submodule K (IsotropicExteriorModel (K := K) W)) ≤
      CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 0 := by
  obtain ⟨m, rfl⟩ := hn
  intro x hx
  have hx' :
      x ∈ (LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm K W))) ^ (m + m) := by
    simpa [ExteriorAlgebra.exteriorPower] using hx
  have hz : (((m + m : ℕ) : ZMod 2)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨m, by omega⟩
  exact Submodule.mem_iSup_of_mem ⟨m + m, hz⟩ hx'
omit [FiniteDimensional K V] in
private theorem zero_evenOdd_zero_le_evenExteriorSubmodule :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 0 ≤ evenExteriorSubmodule (K := K) W := by
  intro x hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
      exact mem_evenExteriorSubmodule_of_mem_exteriorPower (K := K) (W := W)
        (by simp [pow_zero] : algebraMap K (IsotropicExteriorModel (K := K) W) r ∈ ⋀[K]^0 W)
        (by simp)
  | add x y hx hy ihx ihy =>
      exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
      have hodd : (ExteriorAlgebra.ι K m₂) * x ∈ oddExteriorSubmodule (K := K) W := by
        simpa [wedgeAction_apply] using
          wedgeAction_mem_oddExteriorSubmodule (K := K) (W := W) m₂ ih
      have heven :
          (ExteriorAlgebra.ι K m₁) * ((ExteriorAlgebra.ι K m₂) * x) ∈
            evenExteriorSubmodule (K := K) W := by
        simpa [wedgeAction_apply] using
          wedgeAction_mem_evenExteriorSubmodule (K := K) (W := W) m₁ hodd
      simpa [mul_assoc] using heven
omit [FiniteDimensional K V] in
private theorem evenExteriorSubmodule_le_zero_evenOdd_zero :
    evenExteriorSubmodule (K := K) W ≤ CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 0 := by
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
  have hi_even : Even i := by
    by_contra hodd
    exact hne (hx i hodd)
  exact exteriorPower_le_zero_evenOdd_zero_of_even (K := K) (W := W) hi_even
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
    CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 0 =
      evenExteriorSubmodule (K := K) W := by
  exact le_antisymm
    (zero_evenOdd_zero_le_evenExteriorSubmodule (K := K) (W := W))
    (evenExteriorSubmodule_le_zero_evenOdd_zero (K := K) (W := W))
end Spinor
