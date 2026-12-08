-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.exists_fixedCube
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T17:42:23.764664+00:00
-- url     : https://prove2.me/submissions/55517412-4ea7-421d-accd-3f7dc01a33ad

import Mathlib
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
/-
Kirill Khoruzhii, "Crossing decomposition", CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/
The upstream Matrix subdirectory also preserves an Apache 2.0 notice
https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/lean/Lemmata/FockCircuits/Matrix/NOTICE.md
https://www.apache.org/licenses/LICENSE-2.0
Combined from ZIB-IOL/lemmata, Lean FockCircuits, at
https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c/lean/Lemmata/FockCircuits
with the OpenAI Math Lean 4.34.1 compatibility patch at
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches/lemmata-lean4341.patch
Adapted for Lean 4.33.1 by updating tactic lemmas and induction cases
and adding proofs for sorted concatenation and graded commutation. Original module boundaries marked below.
-/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000

namespace Lemmata.FockCircuits.Port433

theorem sortedLT_append {α : Type*} [LinearOrder α] {l t : List α} :
    (l ++ t).SortedLT ↔ l.SortedLT ∧ t.SortedLT ∧ ∀ x ∈ l, ∀ y ∈ t, x < y := by
  simp only [List.sortedLT_iff_pairwise, List.pairwise_append]

open ExteriorAlgebra
variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

private theorem ι_mul_multi (x : M) {n : ℕ} (b : Fin n → M) :
    ι R x * ιMulti R n b = ((-1 : ℤ)^n) • (ιMulti R n b * ι R x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have swap : ι R x * ι R (b 0) = -(ι R (b 0) * ι R x) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap x (b 0))
    rw [ιMulti_succ_apply, ← mul_assoc, swap, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, mul_assoc]

theorem multi_anticomm {m n : ℕ} (a : Fin m → M) (b : Fin n → M) :
    ιMulti R m a * ιMulti R n b = ((-1 : ℤˣ)^(m*n)) • (ιMulti R n b * ιMulti R m a) := by
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ιMulti_succ_apply, mul_assoc, ih, mul_smul_comm, ← mul_assoc, ι_mul_multi,
      smul_mul_assoc, smul_smul, ← pow_add, Nat.succ_mul, mul_assoc]

end Lemmata.FockCircuits.Port433

-- module Lemmata.FockCircuits.Exterior
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

namespace Fock

variable (R : Type*) [CommRing R]

theorem contract_create_add_create_contract (i j : ℕ) (x : Fock R) :
    contract R i (create R j x) + create R j (contract R i x) =
      if i = j then x else 0 := by
  rw [contract_create, sub_add_cancel]

end Fock

end Lemmata.FockCircuits

end

-- module Lemmata.FockCircuits.BasisAction
section
set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem basis_eq_sorted_prod (I : Finset ℕ) :
    basis R I = (I.sort.map (generator R)).prod := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra I =
    (I.sort.map fun i => ExteriorAlgebra.ι R (Finsupp.single i 1)).prod
  simpa only [Finsupp.coe_basisSingleOne] using
    exteriorBasis_eq_sorted_prod R
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)) I

theorem basis_mul_of_not_disjoint {I J : Finset ℕ} (h : ¬Disjoint I J) :
    basis R I * basis R J = 0 := by
  exact ExteriorAlgebra.basis_mul_of_not_disjoint
    (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) h

theorem basis_mul_of_disjoint {I J : Finset ℕ} (h : Disjoint I J) :
    ∃ ε : ℤˣ, basis R I * basis R J = ε • basis R (I ∪ J) := by
  have hd : Disjoint
      (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := h
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [basis, Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using
    ExteriorAlgebra.basis_mul_of_disjoint
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
      (Set.powersetCard.ofCard (s := I) rfl)
      (Set.powersetCard.ofCard (s := J) rfl) hd

theorem create_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    create R i (basis R I) = 0 := by
  rw [create_apply, ← basis_singleton]
  exact basis_mul_of_not_disjoint R (by simpa using hi)

theorem create_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    ∃ ε : ℤˣ, create R i (basis R I) = ε • basis R (insert i I) := by
  obtain ⟨ε, hε⟩ := basis_mul_of_disjoint R
    (I := {i}) (J := I) (by simpa using hi)
  exact ⟨ε, by simpa only [basis_singleton, create_apply, Finset.singleton_union] using hε⟩

theorem contract_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    contract R i (basis R I) = 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
    have hij : i ≠ j := by
      intro h
      apply hi
      simp [h]
    obtain ⟨ε, hε⟩ := create_basis_of_not_mem R hj
    have hb : basis R (insert j I) = ε⁻¹ • create R j (basis R I) := by
      rw [hε]
      exact (inv_smul_smul ε (basis R (insert j I))).symm
    rw [hb, Units.smul_def, map_zsmul, contract_create, if_neg hij, ih hiI]
    simp

theorem contract_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    ∃ ε : ℤˣ, contract R i (basis R I) = ε • basis R (I.erase i) := by
  obtain ⟨ε, hε⟩ := create_basis_of_not_mem R (Finset.notMem_erase i I)
  have hb : basis R I = ε⁻¹ • create R i (basis R (I.erase i)) := by
    rw [hε, Finset.insert_erase hi]
    exact (inv_smul_smul ε (basis R I)).symm
  refine ⟨ε⁻¹, ?_⟩
  rw [hb, Units.smul_def, map_zsmul, contract_create]
  simp [contract_basis_of_not_mem R (Finset.notMem_erase i I), Units.smul_def]

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.Modes
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem createVector_anticommute (v w : OneParticle R) (x : Fock R) :
    createVector R v (createVector R w x) +
      createVector R w (createVector R v x) = 0 := by
  simp only [createVector_apply, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem contractVector_anticommute (v w : OneParticle R) (x : Fock R) :
    contractVector R v (contractVector R w x) +
      contractVector R w (contractVector R v x) = 0 := by
  have h := CliffordAlgebra.contractLeft_comm
    (Q := (0 : QuadraticForm R (OneParticle R)))
    (coordinateDual R v) (coordinateDual R w) x
  exact eq_neg_iff_add_eq_zero.mp h

theorem contractVector_createVector (v w : OneParticle R) (x : Fock R) :
    contractVector R v (createVector R w x) =
      coordinateDual R v w • x -
        createVector R w (contractVector R v x) := by
  exact CliffordAlgebra.contractLeft_ι_mul
    (coordinateDual R v) w x

theorem negative_mul_positive (m n k : ℕ) :
    negativeCoefficient m k * positiveCoefficient n k =
      contractionCoefficient m n * ((k + m).choose (m + n) : ℤ) := by
  have hc : (k + m).choose m * k.choose n =
      (m + n).choose m * (k + m).choose (m + n) := by
    simpa only [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left, Nat.mul_comm] using
      (Nat.choose_mul (n := k + m) (k := m + n) (s := m) (Nat.le_add_right m n)).symm
  unfold negativeCoefficient positiveCoefficient contractionCoefficient
  simp only [mul_assoc]
  congr 1
  exact_mod_cast hc

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.Wick
section
set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

open scoped BigOperators

variable (R : Type*) [CommRing R]

theorem contractVector_normalList (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    contractVector R v (normalList R L x) = wickDerivative R v L x +
      (-1 : R) ^ L.length • normalList R L (contractVector R v x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    have hdd : contractVector R v (contractVector R a.2 x) =
        -contractVector R a.2 (contractVector R v x) :=
      eq_neg_iff_add_eq_zero.mpr (contractVector_anticommute R v a.2 x)
    simp only [normalList_cons, wickDerivative_cons, List.length_cons]
    rw [map_add, map_smul, contractVector_createVector, ih, ih, hdd]
    simp only [map_add, map_smul, map_neg, smul_add,
      smul_neg, smul_smul, pow_succ, mul_neg, mul_one, neg_mul, neg_smul,
      hs, one_smul]
    module

theorem wickDerivative_eq_sum (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    wickDerivative R v L x =
      ∑ j : Fin L.length, ((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
        normalList R (L.eraseIdx j) x := by
  classical
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    rw [wickDerivative_cons, ih, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ]
    calc
      _ = coordinateDual R v a.1 • normalList R L x +
          ∑ j : Fin L.length,
            (-createVector R a.1
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) x) +
            (-1 : R) ^ L.length •
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) (contractVector R a.2 x))) := by
        simp only [map_sum, Finset.smul_sum, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        abel
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hlen := List.length_eraseIdx_add_one j.isLt
        have hs : (-1 : R) ^ L.length =
            -(-1 : R) ^ (L.eraseIdx j).length := by
          calc
            _ = (-1 : R) ^ ((L.eraseIdx j).length + 1) :=
              congrArg (fun n : ℕ => (-1 : R) ^ n) hlen.symm
            _ = _ := by rw [pow_succ]; simp
        rw [hs, normalList_cons]
        simp only [Fin.getElem_fin,
          map_smul, smul_add, smul_smul, pow_succ]
        module

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.Kernel
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.TwoColour

variable (R : Type*) [CommRing R]

theorem factor_commutes_generator (i j : ℕ) :
    factor R i * Fock.generator R j = Fock.generator R j * factor R i := by
  have h : (left R i * right R i) * Fock.generator R j =
      Fock.generator R j * (left R i * right R i) := by
    calc
      _ = left R i * (right R i * Fock.generator R j) := mul_assoc _ _ _
      _ = left R i * -(Fock.generator R j * right R i) := by
        rw [right, generator_swap]
      _ = -((left R i * Fock.generator R j) * right R i) := by
        simp only [mul_neg, mul_assoc]
      _ = Fock.generator R j * (left R i * right R i) := by
        rw [left, generator_swap]
        simp only [neg_mul, neg_neg, mul_assoc]
  simp only [factor, add_mul, mul_add, one_mul, mul_one, h]

theorem factor_commutes_right (i j : ℕ) :
    factor R i * right R j = right R j * factor R i :=
  factor_commutes_generator R i (2 * j + 1)

theorem contract_left_right (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (right R j * x) =
      -(right R j * Fock.contract R (2 * i) x) := by
  have h : 2 * i ≠ 2 * j + 1 := by omega
  simpa only [Fock.create_apply, right, h, ite_false, zero_sub] using
    Fock.contract_create R (2 * i) (2 * j + 1) x

theorem contract_factor (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (factor R j * x) =
      (if i = j then right R j * x else 0) +
        factor R j * Fock.contract R (2 * i) x := by
  have heq : 2 * i = 2 * j ↔ i = j := by omega
  have h := Fock.contract_create R (2 * i) (2 * j)
    (right R j * x)
  simp only [Fock.create_apply, heq, contract_left_right, mul_neg] at h
  simp only [factor, add_mul, one_mul, map_add, mul_assoc, left]
  rw [h]
  by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> noncomm_ring

theorem contract_kernel_of_le (N i : ℕ) (hNi : N ≤ i) :
    Fock.contract R (2 * i) (kernel R N) = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    have hne : i ≠ N := by omega
    simp only [hne, ite_false, ih (by omega), mul_zero, add_zero]

theorem contract_kernel (N i : ℕ) (hiN : i < N) :
    Fock.contract R (2 * i) (kernel R N) = right R i * kernel R N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    by_cases hi : i = N
    · subst i
      rw [if_pos rfl, contract_kernel_of_le R N N le_rfl]
      simp only [mul_zero, add_zero, ← mul_assoc, right_mul_factor]
    · have hiN' : i < N := by omega
      rw [if_neg hi, zero_add, ih hiN', ← mul_assoc,
        factor_commutes_right, mul_assoc]

theorem rightVector_even (N : ℕ) (a : Fin N → R) (i : ℕ) :
    rightVector R N a (2 * i) = 0 := by
  simp only [rightVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have h : 2 * (j : ℕ) + 1 ≠ 2 * i := by omega
  simp only [Finsupp.single_apply, h, ite_false, mul_zero]

theorem coordinateDual_left_right (N : ℕ) (a b : Fin N → R) :
    Fock.coordinateDual R (leftVector R N a) (rightVector R N b) = 0 := by
  simp only [leftVector, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Fock.coordinateDual_single, one_mul,
    rightVector_even, smul_zero, Finset.sum_const_zero]

theorem createVector_left (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (leftVector R N a) = ∑ i, a i • left R i := by
  simp only [leftVector, map_sum, map_smul, left, Fock.generator]

theorem createVector_right (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (rightVector R N a) = ∑ i, a i • right R i := by
  simp only [rightVector, map_sum, map_smul, right, Fock.generator]

theorem contractVector_left (N : ℕ) (a : Fin N → R) (x : Fock R) :
    Fock.contractVector R (leftVector R N a) x =
      ∑ i, a i • Fock.contract R (2 * (i : ℕ)) x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i, a i • Finsupp.single (2 * (i : ℕ)) 1) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (2 * (i : ℕ)) 1) x = _
  rw [Fock.contractVector_single]

theorem contractVector_kernel (N : ℕ) (a : Fin N → R) :
    Fock.contractVector R (leftVector R N a) (kernel R N) =
      ExteriorAlgebra.ι R (rightVector R N a) * kernel R N := by
  rw [contractVector_left, createVector_right, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [contract_kernel R N i i.isLt, smul_mul_assoc]

theorem normalList_create_of_orthogonal
    (L : List (OneParticle R × OneParticle R)) (y : OneParticle R) (x : Fock R)
    (h : ∀ a ∈ L, Fock.coordinateDual R a.2 y = 0) :
    Fock.normalList R L (Fock.createVector R y x) =
      (-1 : R) ^ L.length • Fock.createVector R y (Fock.normalList R L x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have ha : Fock.coordinateDual R a.2 y = 0 := h a (by simp)
    have hL : ∀ b ∈ L, Fock.coordinateDual R b.2 y = 0 :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hcc (z : Fock R) :
        Fock.createVector R a.1 (Fock.createVector R y z) =
          -Fock.createVector R y (Fock.createVector R a.1 z) :=
      eq_neg_iff_add_eq_zero.mpr (Fock.createVector_anticommute R a.1 y z)
    have hdc : Fock.contractVector R a.2 (Fock.createVector R y x) =
        -Fock.createVector R y (Fock.contractVector R a.2 x) := by
      rw [Fock.contractVector_createVector, ha, zero_smul, zero_sub]
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [Fock.normalList_cons, List.length_cons]
    rw [ih _ hL, hdc, map_neg, ih _ hL]
    simp only [map_smul, hcc, pow_succ, mul_neg, mul_one, neg_smul,
      smul_neg, smul_add, smul_smul, hs, one_smul, map_add]
    match_scalars <;>
      rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
      simp [hsign]

theorem normalList_kernel (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    Fock.normalList R (colouredList R N L) (kernel R N) =
      colouredProduct R N L * kernel R N := by
  induction L with
  | nil => simp [colouredList, colouredProduct]
  | cons a L ih =>
    have horth : ∀ b ∈ colouredList R N L,
        Fock.coordinateDual R b.2 (rightVector R N a.2) = 0 := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact coordinateDual_left_right R N c.2 a.2
    have hmove := normalList_create_of_orthogonal R (colouredList R N L)
      (rightVector R N a.2) (kernel R N) horth
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [colouredList, List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contractVector_kernel]
    change ExteriorAlgebra.ι R (leftVector R N a.1) *
        Fock.normalList R (colouredList R N L) (kernel R N) +
      (-1 : R) ^ L.length • Fock.normalList R (colouredList R N L)
        (Fock.createVector R (rightVector R N a.2) (kernel R N)) = _
    rw [hmove]
    simp only [colouredList, List.length_map] at hs ⊢
    rw [smul_smul, hs, one_smul]
    simp only [Fock.createVector_apply]
    simp only [colouredList] at ih
    rw [← add_mul, ih]
    simp only [colouredProduct, List.map_cons, List.prod_cons, mul_assoc]

end Lemmata.FockCircuits.TwoColour

end

-- module Lemmata.FockCircuits.FiniteIdentity
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem dualSign_mul_self (I : Finset ℕ) : dualSign I * dualSign I = 1 := by
  simp only [dualSign, ← mul_pow]
  simp

theorem contraction_reversal_sign (m n : ℕ) :
    Fock.contractionCoefficient n m * (-1 : ℤ) ^ (m + n + 1) =
      -Fock.contractionCoefficient m n := by
  have hc : (n + m).choose n = (m + n).choose m := by
    rw [Nat.choose_symm_add (a := n) (b := m), Nat.add_comm n m]
  have hs : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  unfold Fock.contractionCoefficient
  rw [hc]
  simp only [pow_add, pow_one]
  calc
    _ = -(((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) *
          ((-1 : ℤ) ^ m * ((m + n).choose m : ℤ))) := by ring
    _ = _ := by rw [hs]; ring

variable (R : Type*) [CommRing R]

theorem substitution_basis (L : ℕ) (I : Index L) :
    ExteriorAlgebra.map (substitution R L) (Fock.basis R I.val) =
      TwoColour.colouredProduct R L (sourceWord R L I) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod]
  unfold sourceWord TwoColour.colouredProduct
  rw [List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  simp [Fock.generator, substitution_single]

theorem kernel_single (L : ℕ) (I : Index L) (c : R) :
    kernel R L (Pi.single I c) = c •
      Fock.normalList R (TwoColour.colouredList R L (sourceWord R L I))
        (TwoColour.kernel R L) := by
  rw [kernel, realize_single, map_smul, smul_mul_assoc, substitution_basis]
  rw [TwoColour.normalList_kernel]

theorem inversePrefix_eq_trunc (d M : ℕ) :
    inversePrefix R d M =
      PowerSeries.trunc M (PowerSeries.mk fun j => ((d + j).choose d : R)) := by
  ext n
  simp [inversePrefix_coeff, PowerSeries.coeff_trunc]

theorem inversePrefix_mul_coeff (d M n : ℕ) (hn : n < M) :
    (inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1)).coeff n =
      if n = 0 then 1 else 0 := by
  let f : PowerSeries R := PowerSeries.mk fun j => ((d + j).choose d : R)
  have h := congrArg (fun p : Polynomial R => p.coeff n)
    (PowerSeries.trunc_trunc_mul (n := M) f ((1 - PowerSeries.X) ^ (d + 1)))
  simp only [PowerSeries.coeff_trunc, hn, ite_true] at h
  have hf : f * (1 - PowerSeries.X) ^ (d + 1) = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R d
  rw [hf] at h
  rw [← Polynomial.coeff_coe]
  simpa only [f, inversePrefix_eq_trunc, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, PowerSeries.coeff_one] using h

theorem inversePrefix_boundary_dvd (d M : ℕ) :
    Polynomial.X ^ M ∣ inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1) - 1 := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_sub, inversePrefix_mul_coeff R d M n hn, Polynomial.coeff_one]
  simp

theorem constantTerm_eq_zero_of_upperBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (ha : a < 0) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem constantTerm_eq_zero_of_lowerBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (ha : 0 < a) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem upperBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q b) :
    UpperBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q b) :
    LowerBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem upperBound_monomial (c : R) (n a : ℤ) (hn : n ≤ a) :
    UpperBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem lowerBound_monomial (c : R) (n a : ℤ) (hn : a ≤ n) :
    LowerBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem upperBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, UpperBound R (f i) a) : UpperBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, LowerBound R (f i) a) : LowerBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem forwardContraction_upperBound (L m n : ℕ) :
    UpperBound R (forwardTail R 0 L m n) (-2 * ((m : ℤ) + n + 1)) := by
  apply upperBound_sum
  intro k hk
  by_cases hnk : n ≤ k
  · apply upperBound_monomial
    omega
  · have hkn : k < n := by omega
    have hz : forwardMonomial R m n k = 0 := by
      simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkn]
    rw [hz]
    exact upperBound_zero R _

theorem reverseContraction_lowerBound (L m n : ℕ) :
    LowerBound R (reverseTail R 0 L m n) 0 := by
  apply lowerBound_sum
  intro k hk
  by_cases hmk : m ≤ k
  · apply lowerBound_monomial
    omega
  · have hkm : k < m := by omega
    have hz : reverseMonomial R m n k = 0 := by
      simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkm]
    rw [hz]
    exact lowerBound_zero R _

theorem sum_range_shift (f : ℕ → LaurentPolynomial R) (n L : ℕ) (hnL : n ≤ L)
    (hf : ∀ k < n, f k = 0) :
    (∑ k ∈ Finset.range L, f k) = ∑ j ∈ Finset.range (L - n), f (n + j) := by
  have hz : ∑ k ∈ Finset.range n, f k = 0 :=
    Finset.sum_eq_zero fun k hk => hf k (Finset.mem_range.mp hk)
  have hL : n + (L - n) = L := Nat.add_sub_of_le hnL
  calc
    _ = ∑ k ∈ Finset.range (n + (L - n)), f k := by rw [hL]
    _ = (∑ k ∈ Finset.range n, f k) +
        ∑ j ∈ Finset.range (L - n), f (n + j) := by rw [Finset.sum_range_add]
    _ = _ := by rw [hz, zero_add]

theorem forwardContraction_prefix (L m n : ℕ) (hnL : n ≤ L) :
    forwardTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient m n : R) *
        LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) *
          (inversePrefix R (m + n) (L - n)).eval₂
            LaurentPolynomial.C (LaurentPolynomial.T (-2)) := by
  classical
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ n L hnL (by
    intro k hk
    simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : n + j + m = (m + n) + j := by omega
  have he : -2 * (((n + j : ℕ) : ℤ) + m + 1) =
      -2 * ((m : ℤ) + n + 1) + (j : ℤ) * (-2) := by push_cast; ring
  simp only [forwardMonomial, Fock.negative_mul_positive, hN, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he, LaurentPolynomial.T_add]
  ring

theorem reverseContraction_prefix (L m n : ℕ) (hmL : m ≤ L) :
    reverseTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient n m : R) *
        (inversePrefix R (m + n) (L - m)).eval₂
          LaurentPolynomial.C (LaurentPolynomial.T 2) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ m L hmL (by
    intro k hk
    simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : m + j + n = (m + n) + j := by omega
  have hD : n + m = m + n := by omega
  have he : 2 * (((m + j : ℕ) : ℤ) - m) = (j : ℤ) * 2 := by push_cast; ring
  simp only [reverseMonomial, Fock.negative_mul_positive, hN, hD, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he]
  ring

theorem polynomial_eval_upperBound (p : Polynomial R) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply upperBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply upperBound_monomial
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ha

theorem polynomial_eval_lowerBound (p : Polynomial R) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply lowerBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply lowerBound_monomial
  exact mul_nonneg (Int.natCast_nonneg k) ha

theorem polynomial_eval_upperBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : UpperBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using upperBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using upperBound_mul R hT (polynomial_eval_upperBound R q a ha)

theorem polynomial_eval_lowerBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : LowerBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using lowerBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using lowerBound_mul R hT (polynomial_eval_lowerBound R q a ha)

theorem inversePrefix_cleared_upperBound (d M : ℕ) :
    UpperBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-2)) *
        (1 - LaurentPolynomial.T (-2)) ^ (d + 1) - 1) (-2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_upperBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) (-2) (by omega)

theorem inversePrefix_cleared_lowerBound (d M : ℕ) :
    LowerBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2) *
        (1 - LaurentPolynomial.T 2) ^ (d + 1) - 1) (2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_lowerBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) 2 (by omega)

theorem forwardContraction_cleared (L m n : ℕ) (hnL : n ≤ L) :
    UpperBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * forwardTail R 0 L m n -
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (-2 * ((L - n : ℕ) : ℤ)) := by
  rw [forwardContraction_prefix R L m n hnL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient m n : R)
  let P := (inversePrefix R (m + n) (L - n)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T (-2))
  have hs : (LaurentPolynomial.T 2 - 1) *
      (LaurentPolynomial.T (-2) : LaurentPolynomial R) =
        1 - LaurentPolynomial.T (-2) := by
    rw [sub_mul, ← LaurentPolynomial.T_add]
    norm_num
  have hT : (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
      LaurentPolynomial.T (-2) ^ (m + n + 1) := by
    rw [LaurentPolynomial.T_pow]
    congr 1
    push_cast
    ring
  have hp : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
      (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
        (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) := by
    rw [hT, ← mul_pow, hs]
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
        (γ * LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) * P) - γ =
      γ * (P * (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) - 1) := by
    calc
      _ = γ * (((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
          LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1))) * P - 1) := by ring
      _ = _ := by rw [hp]; ring
  rw [he]
  have hγ : UpperBound R γ 0 := by
    simpa [γ] using upperBound_monomial R (Fock.contractionCoefficient m n : R) 0 0 le_rfl
  simpa only [zero_add] using
    upperBound_mul R hγ (inversePrefix_cleared_upperBound R (m + n) (L - n))

theorem reverseContraction_cleared (L m n : ℕ) (hmL : m ≤ L) :
    LowerBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * reverseTail R 0 L m n +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (2 * ((L - m : ℕ) : ℤ)) := by
  rw [reverseContraction_prefix R L m n hmL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient n m : R)
  let P := (inversePrefix R (m + n) (L - m)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T 2)
  have hsign : γ * (-1 : LaurentPolynomial R) ^ (m + n + 1) =
      -LaurentPolynomial.C (Fock.contractionCoefficient m n : R) := by
    simpa only [γ, map_intCast, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one] using
      congrArg (Int.castRingHom (LaurentPolynomial R)) (contraction_reversal_sign m n)
  have hγ : LowerBound R (γ * (-1 : LaurentPolynomial R) ^ (m + n + 1)) 0 := by
    rw [hsign]
    simpa using lowerBound_monomial R (-(Fock.contractionCoefficient m n : R)) 0 0 le_rfl
  have hs : (LaurentPolynomial.T 2 - 1 : LaurentPolynomial R) =
      (-1) * (1 - LaurentPolynomial.T 2) := by ring
  have hΓ : (LaurentPolynomial.C (Fock.contractionCoefficient m n : R) : LaurentPolynomial R) =
      -(γ * (-1) ^ (m + n + 1)) := by rw [hsign]; simp
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * (γ * P) +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R) =
      (γ * (-1) ^ (m + n + 1)) * (P * (1 - LaurentPolynomial.T 2) ^ (m + n + 1) - 1) := by
    rw [hΓ, hs, mul_pow]
    ring
  rw [he]
  simpa only [zero_add] using
    lowerBound_mul R hγ (inversePrefix_cleared_lowerBound R (m + n) (L - m))

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.KernelCoevaluation
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem exteriorBasis_mul_ordered {M D : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder D] (b : Module.Basis D R M) (I J : Finset D)
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J = b.ExteriorAlgebra (I ∪ J) := by
  have hsort : (I ∪ J).sort = I.sort ++ J.sort := by
    apply (Finset.sortedLT_sort _).eq_of_mem_iff
    · exact Lemmata.FockCircuits.Port433.sortedLT_append.mpr ⟨I.sortedLT_sort, J.sortedLT_sort,
        by simpa only [Finset.mem_sort] using hIJ⟩
    · intro d
      simp
  rw [Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b, hsort, List.map_append, List.prod_append]

theorem colourBasis_split (I J : Finset ℕ) :
    colourBasis R (colourIndex I ∅) * colourBasis R (colourIndex ∅ J) =
      colourBasis R (colourIndex I J) := by
  unfold colourBasis
  have hIJ : ∀ i ∈ colourIndex I ∅, ∀ j ∈ colourIndex ∅ J, i < j := by
    intro i hi j hj
    simp only [colourIndex, Finset.image_empty, Finset.union_empty,
      Finset.empty_union] at hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact Sum.Lex.sep a b
  simpa only [colourIndex, Finset.image_empty, Finset.union_empty,
    Finset.empty_union] using exteriorBasis_mul_ordered R
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
        (Equiv.natSumNatEquivNat.symm.trans toLex))
      (colourIndex I ∅) (colourIndex ∅ J) hIJ

theorem sort_image_strictMono {D E : Type*} [LinearOrder D] [LinearOrder E]
    (f : D → E) (hf : StrictMono f) (I : Finset D) :
    (I.image f).sort = I.sort.map f := by
  apply (I.image f).sortedLT_sort.eq_of_mem_iff
    (hf.sortedLT_listMap.mpr I.sortedLT_sort)
  intro d
  simp

theorem colourBasis_left_word (I : Finset ℕ) :
    colourBasis R (colourIndex I ∅) = (I.sort.map (TwoColour.left R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.union_empty]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inl h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply]
  rfl

theorem colourBasis_right_word (I : Finset ℕ) :
    colourBasis R (colourIndex ∅ I) = (I.sort.map (TwoColour.right R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.empty_union]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inr h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply]
  rfl

theorem leftInclusion_basis (I : Finset ℕ) :
    leftInclusion R (Fock.basis R I) = colourBasis R (colourIndex I ∅) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod, colourBasis_left_word,
    List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact leftInclusion_generator R i

theorem colourIndex_eq_iff (I J K L : Finset ℕ) :
    colourIndex I J = colourIndex K L ↔ I = K ∧ J = L := by
  constructor
  · intro h
    constructor
    · apply Finset.ext
      intro i
      calc
        i ∈ I ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ K := by simp [colourIndex]
    · apply Finset.ext
      intro i
      calc
        i ∈ J ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ L := by simp [colourIndex]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem leftInclusion_right_coefficient (x : Fock R) (I J K : Finset ℕ) :
    (colourBasis R).repr
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) (colourIndex I K) =
      if J = K then (Fock.basis R).repr x I else 0 := by
  classical
  let F : Fock R →ₗ[R] R :=
    ((Finsupp.lapply (colourIndex I K)).comp (colourBasis R).repr.toLinearMap).comp
      ((LinearMap.mulRight R (colourBasis R (colourIndex ∅ J))).comp
        (leftInclusion R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    if J = K then (Finsupp.lapply I).comp (Fock.basis R).repr.toLinearMap else 0
  have h : F = G := by
    apply (Fock.basis R).ext
    intro A
    by_cases hJK : J = K <;>
      simp [F, G, hJK, leftInclusion_basis, colourBasis_split, colourIndex_eq_iff,
        Finsupp.single_apply]
  by_cases hJK : J = K <;> simpa [F, G, hJK] using LinearMap.congr_fun h x

theorem right_word_move (j : ℕ) (I : List ℕ) :
    TwoColour.right R j * (I.map (TwoColour.left R)).prod =
      (-1 : R) ^ I.length •
        ((I.map (TwoColour.left R)).prod * TwoColour.right R j) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hc : TwoColour.right R j * TwoColour.left R i =
        -(TwoColour.left R i * TwoColour.right R j) := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact Fock.generator_anticommute R _ _
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, hc]
    simp only [neg_mul, mul_assoc, ih, mul_smul_comm, ← smul_neg,
      pow_succ, mul_neg, mul_one, neg_smul]

theorem paired_word_ordering (I : List ℕ) :
    (I.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (-1 : R) ^ (I.length.choose 2) •
        ((I.map (TwoColour.left R)).prod * (I.map (TwoColour.right R)).prod) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih]
    calc
      _ = (-1 : R) ^ (I.length.choose 2) •
          (TwoColour.left R i *
            ((TwoColour.right R i * (I.map (TwoColour.left R)).prod) *
              (I.map (TwoColour.right R)).prod)) := by
        simp only [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (I.length.choose 2) •
          ((-1 : R) ^ I.length •
            ((TwoColour.left R i * (I.map (TwoColour.left R)).prod) *
              (TwoColour.right R i * (I.map (TwoColour.right R)).prod))) := by
        rw [right_word_move]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = _ := by
        rw [smul_smul, ← pow_add]
        congr 2
        simp [Nat.choose_succ_succ, Nat.add_comm]

theorem paired_word_basis (I : Finset ℕ) :
    (I.sort.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [paired_word_ordering, ← colourBasis_left_word, ← colourBasis_right_word,
    colourBasis_split]
  congr 1
  simp [dualSign, Nat.choose_two_right]

theorem pairedWord_insert_max {I : Finset ℕ} {j : ℕ}
    (hI : ∀ i ∈ I, i < j) :
    pairedWord R (insert j I) =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have hsort : (insert j I).sort = I.sort ++ [j] := by
    apply (insert j I).sortedLT_sort.eq_of_mem_iff
    · exact Lemmata.FockCircuits.Port433.sortedLT_append.mpr ⟨I.sortedLT_sort, by simp [List.sortedLT_iff_pairwise],
        by simpa using hI⟩
    · intro i
      simp [or_comm]
  simp only [pairedWord, hsort, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]

theorem pair_commutes_pairedWord (j : ℕ) (I : Finset ℕ) :
    (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have h : Commute (TwoColour.factor R j) (pairedWord R I) := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (show Commute (TwoColour.factor R j) (TwoColour.left R i) from
      TwoColour.factor_commutes_generator R j (2 * i)).mul_right
        (show Commute (TwoColour.factor R j) (TwoColour.right R i) from
          TwoColour.factor_commutes_generator R j (2 * i + 1))
  have he : pairedWord R I +
      (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I + pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
    simpa only [TwoColour.factor, add_mul, one_mul, mul_add, mul_one] using h.eq
  exact add_left_cancel he

theorem kernel_pairedWord (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset, pairedWord R I := by
  induction L with
  | zero => simp [pairedWord]
  | succ L ih =>
    rw [TwoColour.kernel_succ, ih, Finset.mul_sum, Finset.range_add_one,
      Finset.sum_powerset_insert (by simp), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    have hIL : ∀ i ∈ I, i < L := fun i hi =>
      Finset.mem_range.mp (Finset.mem_powerset.mp hI hi)
    rw [pairedWord_insert_max R hIL]
    simp only [TwoColour.factor, add_mul, one_mul, pair_commutes_pairedWord]

theorem kernel_coevaluation (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset,
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [kernel_pairedWord]
  apply Finset.sum_congr rfl
  intro I hI
  exact paired_word_basis R I

theorem kernel_diagonal_coefficient (L : ℕ) (I J : Finset ℕ) :
    (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) =
      if I = J ∧ I ⊆ Finset.range L then (dualSign I : R) else 0 := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply, colourIndex_eq_iff]
  by_cases hIJ : I = J
  · subst J
    simp [Finset.mem_powerset]
  · have hz (K : Finset ℕ) : ¬(K = I ∧ K = J) := by
      rintro ⟨rfl, rfl⟩
      exact hIJ rfl
    simp [hIJ, hz]

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.KernelOperators
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem leftParticle_even (v : OneParticle R) (i : ℕ) :
    leftParticle R v (2 * i) = v i := by
  have h : (Finsupp.lapply (2 * i)).comp (leftParticle R) = Finsupp.lapply i := by
    apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
    intro j
    by_cases hji : j = i
    · subst j
      simp [Finsupp.lapply_apply]
    · have hne : 2 * j ≠ 2 * i := by omega
      simp [Finsupp.lapply_apply, hji, hne]
  exact LinearMap.congr_fun h v

theorem contract_right_word (i : ℕ) (J : List ℕ) :
    Fock.contract R (2 * i) (J.map (TwoColour.right R)).prod = 0 := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [List.map_cons, List.prod_cons, TwoColour.contract_left_right,
      ih, mul_zero, neg_zero]

theorem contract_leftInclusion_mul_right (i : ℕ) (x : Fock R) (J : Finset ℕ) :
    Fock.contract R (2 * i) (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contract R i x) * colourBasis R (colourIndex ∅ J) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, ← Algebra.smul_def, map_smul, colourBasis_right_word,
      contract_right_word]
    simp [Fock.contract, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    simp only [map_add, add_mul, hx, hy]
  | ι_mul x v ih =>
    have hm (y z : Fock R) : leftInclusion R (y * z) =
        leftInclusion R y * leftInclusion R z := (leftInclusion R).map_mul y z
    have hι : leftInclusion R (ExteriorAlgebra.ι R v) =
        ExteriorAlgebra.ι R (leftParticle R v) :=
      ExteriorAlgebra.map_apply_ι _ _
    have hd (w : OneParticle R) (k : ℕ) (z : Fock R) :
        Fock.contract R k (ExteriorAlgebra.ι R w * z) =
          w k • z - ExteriorAlgebra.ι R w * Fock.contract R k z := by
      simpa only [Fock.contract, Finsupp.lapply_apply] using
        (CliffordAlgebra.contractLeft_ι_mul
          (Q := (0 : QuadraticForm R (OneParticle R))) (Finsupp.lapply k) w z)
    rw [hm, hι, mul_assoc, hd, leftParticle_even, ih, hd,
      map_sub, map_smul, hm, hι]
    simp only [smul_mul_assoc, sub_mul, mul_assoc]

theorem coordinateDual_finiteVector (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (finiteVector R L a) (finiteVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R))
    (finiteVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, finiteVector_apply, smul_eq_mul]

theorem leftParticle_finiteVector (L : ℕ) (a : Fin L → R) :
    leftParticle R (finiteVector R L a) = TwoColour.leftVector R L a := by
  simp [finiteVector, TwoColour.leftVector]

theorem contractVector_finiteVector (L : ℕ) (a : Fin L → R) (x : Fock R) :
    Fock.contractVector R (finiteVector R L a) x =
      ∑ i, a i • Fock.contract R i x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R)) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (i : ℕ) (1 : R)) x = _
  rw [Fock.contractVector_single]

theorem createVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.createVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.createVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  simp only [Fock.createVector_apply, map_mul, leftInclusion_ι,
    leftParticle_finiteVector, mul_assoc]

theorem contractVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.contractVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contractVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  rw [TwoColour.contractVector_left, contractVector_finiteVector]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
    contract_leftInclusion_mul_right]

theorem normalList_leftInclusion_mul_right (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (x : Fock R) (J : Finset ℕ) :
    Fock.normalList R (TwoColour.colouredList R L S)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.normalList R (plainList R L S) x) *
        colourBasis R (colourIndex ∅ J) := by
  induction S generalizing x with
  | nil => simp [TwoColour.colouredList, plainList]
  | cons a S ih =>
    simp only [TwoColour.colouredList, plainList, List.map_cons,
      Fock.normalList_cons, List.length_map]
    change Fock.createVector R (TwoColour.leftVector R L a.1)
        (Fock.normalList R (TwoColour.colouredList R L S)
          (leftInclusion R x * colourBasis R (colourIndex ∅ J))) +
        (-1 : R) ^ S.length • Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.contractVector R (TwoColour.leftVector R L a.2)
            (leftInclusion R x * colourBasis R (colourIndex ∅ J))) = _
    rw [ih, createVector_leftInclusion_mul_right,
      contractVector_leftInclusion_mul_right, ih]
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, plainList]

theorem normalList_kernel_coevaluation (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) :
    Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L) =
      ∑ J ∈ (Finset.range L).powerset, (dualSign J : R) •
        (leftInclusion R (Fock.normalList R (plainList R L S) (Fock.basis R J)) *
          colourBasis R (colourIndex ∅ J)) := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro J hJ
  congr 1
  rw [← colourBasis_split, ← leftInclusion_basis, normalList_leftInclusion_mul_right]

theorem normalList_kernel_coefficient (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) *
        (Fock.basis R).repr (Fock.normalList R (plainList R L S) (Fock.basis R J.val)) I.val := by
  rw [normalList_kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, leftInclusion_right_coefficient]
  simp

theorem matrix_single_eq_normalList (L : ℕ) (A I J : Index L) (c : R) :
    matrix R L (Pi.single A c) I J = c *
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by
  rw [matrix, kernel_single, map_smul, Finsupp.smul_apply, smul_eq_mul,
    normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  calc
    _ = c * ((dualSign J.val : R) * (dualSign J.val : R)) *
        (Fock.basis R).repr
          (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by ring
    _ = _ := by rw [hs, mul_one]

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.KernelRectangle
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.KernelRectangle

noncomputable section

variable {R D E M X : Type*} [CommRing R] [Fintype D]
  [AddCommGroup M] [Module R M]

theorem coefficientMatrix_comp_projection (b : Module.Basis E R M) (index : D → E)
    (S T : M →ₗ[R] M) (i j : D) :
    coefficientMatrix b index (T.comp ((projection b index).comp S)) i j =
      ∑ k, coefficientMatrix b index S k j * coefficientMatrix b index T i k := by
  simp only [coefficientMatrix, LinearMap.comp_apply, projection_apply, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

end

end Lemmata.FockCircuits.KernelRectangle

end

-- module Lemmata.FockCircuits.OperatorMatrix
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

theorem finiteProjection_basis {L : ℕ} (I : Finset ℕ) (hI : I ⊆ Finset.range L) :
    finiteProjection R L (Fock.basis R I) = Fock.basis R I :=
  KernelRectangle.projection_basis (Fock.basis R) (fun I : Index L => I.val)
    Subtype.val_injective ⟨I, Finset.mem_powerset.mpr hI⟩

theorem finiteProjection_create_basis {L i : ℕ} (hi : i < L) (I : Index L) :
    finiteProjection R L (Fock.create R i (Fock.basis R I.val)) =
      Fock.create R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · simp only [Fock.create_basis_of_mem R hmem, map_zero]
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (insert i I.val)
      (Finset.insert_subset (Finset.mem_range.mpr hi) (Finset.mem_powerset.mp I.property))]

theorem finiteProjection_contract_basis {L : ℕ} (i : ℕ) (I : Index L) :
    finiteProjection R L (Fock.contract R i (Fock.basis R I.val)) =
      Fock.contract R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (I.val.erase i)
      ((Finset.erase_subset i I.val).trans (Finset.mem_powerset.mp I.property))]
  · simp only [Fock.contract_basis_of_not_mem R hmem, map_zero]

theorem finiteProjection_operator {L : ℕ} (T : Fock R →ₗ[R] Fock R)
    (hT : ∀ I : Index L,
      finiteProjection R L (T (Fock.basis R I.val)) = T (Fock.basis R I.val))
    (v : Fock R) (hv : finiteProjection R L v = v) :
    finiteProjection R L (T v) = T v := by
  have hh := congrArg T hv
  calc
    finiteProjection R L (T v) = finiteProjection R L (T (finiteProjection R L v)) :=
      congrArg (finiteProjection R L) hh.symm
    _ = T (finiteProjection R L v) := by
      change finiteProjection R L (T (∑ I : Index L,
        (Fock.basis R).repr v I.val • Fock.basis R I.val)) =
        T (∑ I : Index L, (Fock.basis R).repr v I.val • Fock.basis R I.val)
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro I hI
      rw [hT I]
    _ = T v := hh

theorem finiteProjection_create {L i : ℕ} (hi : i < L) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.create R i v) = Fock.create R i v :=
  finiteProjection_operator R (Fock.create R i) (finiteProjection_create_basis R hi) v hv

theorem finiteProjection_contract {L : ℕ} (i : ℕ) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contract R i v) = Fock.contract R i v :=
  finiteProjection_operator R (Fock.contract R i) (finiteProjection_contract_basis R i) v hv

theorem createVector_finiteVector (L : ℕ) (a : Fin L → R) (v : Fock R) :
    Fock.createVector R (finiteVector R L a) v = ∑ i, a i • Fock.create R i v := by
  simp only [Fock.createVector_apply, finiteVector, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc, Fock.create_apply, Fock.generator]

theorem finiteProjection_createVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.createVector R (finiteVector R L a) v) =
      Fock.createVector R (finiteVector R L a) v := by
  simp only [createVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_create R i.isLt v hv]

theorem finiteProjection_contractVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contractVector R (finiteVector R L a) v) =
      Fock.contractVector R (finiteVector R L a) v := by
  simp only [contractVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_contract R i v hv]

theorem finiteProjection_normalList {L : ℕ}
    (S : List ((Fin L → R) × (Fin L → R))) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.normalList R (plainList R L S) v) =
      Fock.normalList R (plainList R L S) v := by
  induction S generalizing v with
  | nil => simpa only [plainList, List.map_nil, Fock.normalList_nil, LinearMap.id_apply] using hv
  | cons a S ih =>
      simp only [plainList] at ih
      simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, map_add, map_smul]
      rw [finiteProjection_createVector R a.1 _ (ih v hv)]
      rw [ih _ (finiteProjection_contractVector R a.2 v hv)]

end

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.Duality
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

open scoped BigOperators

theorem rightProjection_left_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I ∅)) = if I = ∅ then 1 else 0 := by
  rw [colourBasis_left_word, map_list_prod, List.map_map]
  cases h : I.sort with
  | nil =>
    have hI : I = ∅ := by
      have hs := congrArg List.toFinset h
      simpa using hs
    simp [hI]
  | cons i rest =>
    have hI : I ≠ ∅ := by
      intro hI
      subst I
      simp at h
    simp [hI, Function.comp_def]

theorem rightProjection_right_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex ∅ I)) = Fock.basis R I := by
  rw [colourBasis_right_word, map_list_prod, List.map_map]
  simp only [Function.comp_def, rightProjection_right]
  exact (Fock.basis_eq_sorted_prod R I).symm

theorem rightProjection_colourBasis (I J : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I J)) =
      if I = ∅ then Fock.basis R J else 0 := by
  have hm (x y : Fock R) : rightProjection R (x * y) =
      rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
  rw [← colourBasis_split, hm, rightProjection_left_word, rightProjection_right_word]
  split_ifs <;> simp

theorem colourIndex_surjective (K : Finset (ℕ ⊕ₗ ℕ)) :
    ∃ I J : Finset ℕ, colourIndex I J = K := by
  classical
  let S : Finset (ℕ ⊕ ℕ) := K.image ofLex
  refine ⟨S.toLeft, S.toRight, ?_⟩
  ext z
  cases h : ofLex z with
  | inl i =>
    have hz : z = toLex (Sum.inl i) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]
  | inr j =>
    have hz : z = toLex (Sum.inr j) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]

theorem rightProjection_coefficient (x : Fock R) (J : Finset ℕ) :
    (Fock.basis R).repr (rightProjection R x) J =
      (colourBasis R).repr x (colourIndex ∅ J) := by
  classical
  let F : Fock R →ₗ[R] R :=
    (Finsupp.lapply J).comp ((Fock.basis R).repr.toLinearMap.comp (rightProjection R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    (Finsupp.lapply (colourIndex ∅ J)).comp (colourBasis R).repr.toLinearMap
  have h : F = G := by
    apply (colourBasis R).ext
    intro K
    obtain ⟨I, T, rfl⟩ := colourIndex_surjective K
    by_cases hI : I = ∅ <;>
      simp [F, G, hI, rightProjection_colourBasis, Finsupp.single_apply,
        colourIndex_eq_iff, eq_comm]
  simpa [F, G] using LinearMap.congr_fun h x

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.PartialCancellation
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem upperBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hab : a ≤ b) : UpperBound R p b :=
  fun i hi => (hp i hi).trans hab

theorem lowerBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hab : b ≤ a) : LowerBound R p b :=
  fun i hi => hab.trans (hp i hi)

theorem upperBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q a) : UpperBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem lowerBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q a) : LowerBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem multiplier_upperBound (d : ℕ) :
    UpperBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) (2 * (d : ℤ)) := by
  have hT : UpperBound R (LaurentPolynomial.T 2) 2 := by
    simpa using upperBound_monomial R 1 2 2 le_rfl
  have hC : UpperBound R (-1) 2 := by
    simpa using upperBound_monomial R (-1) 0 2 (by omega)
  have hs : UpperBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 2 := by
    simpa only [sub_eq_add_neg] using upperBound_add R hT hC
  induction d with
  | zero => simpa using upperBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    simpa only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using
      upperBound_mul R ih hs

theorem multiplier_lowerBound (d : ℕ) :
    LowerBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) 0 := by
  have hT : LowerBound R (LaurentPolynomial.T 2) 0 := by
    simpa using lowerBound_monomial R 1 2 0 (by omega)
  have hC : LowerBound R (-1) 0 := by
    simpa using lowerBound_monomial R (-1) 0 0 le_rfl
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa only [sub_eq_add_neg] using lowerBound_add R hT hC
  induction d with
  | zero => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    rw [pow_succ]
    simpa only [zero_add] using lowerBound_mul R ih hs

theorem list_prod_power_factors {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) :
    (P.map fun x => s ^ p x * f x).prod =
      s ^ (P.map p).sum * (P.map f).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

theorem weighted_product_factor {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) (d : ℕ) (hp : (P.map p).sum ≤ d) :
    s ^ d * (P.map f).prod =
      s ^ (d - (P.map p).sum) * (P.map fun x => s ^ p x * f x).prod := by
  rw [list_prod_power_factors R P s p f, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hp]

theorem upperBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0) : UpperBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using upperBound_mul R (hf p (by simp)) (ih hP)

theorem lowerBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0) : LowerBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using lowerBound_mul R (hf p (by simp)) (ih hP)

theorem product_difference_upperBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0)
    (hg : ∀ p ∈ P, UpperBound R (g p) 0)
    (he : ∀ p ∈ P, UpperBound R (f p - g p) a) :
    UpperBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, UpperBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, UpperBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := upperBound_mul R (he p (by simp)) (upperBound_list_prod R P f hfP)
    have h₂ := upperBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact upperBound_add R (by simpa using h₁) (by simpa using h₂)

theorem product_difference_lowerBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0)
    (hg : ∀ p ∈ P, LowerBound R (g p) 0)
    (he : ∀ p ∈ P, LowerBound R (f p - g p) a) :
    LowerBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, LowerBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, LowerBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := lowerBound_mul R (he p (by simp)) (lowerBound_list_prod R P f hfP)
    have h₂ := lowerBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact lowerBound_add R (by simpa using h₁) (by simpa using h₂)

theorem pairConstant_upperBound (p : ℕ × ℕ) : UpperBound R (pairConstant R p) 0 := by
  simpa [pairConstant] using upperBound_monomial R (Fock.contractionCoefficient p.1 p.2 : R) 0 0 le_rfl

theorem neg_pairConstant_lowerBound (p : ℕ × ℕ) : LowerBound R (-pairConstant R p) 0 := by
  simpa [pairConstant] using lowerBound_monomial R (-(Fock.contractionCoefficient p.1 p.2 : R)) 0 0 le_rfl

theorem forward_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) :
    UpperBound R ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod)
      (-2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, UpperBound R (clearedForward R L p - pairConstant R p)
      (-2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hn := hP p hp
    exact upperBound_mono R (forwardContraction_cleared R L p.1 p.2 (by omega)) (by omega)
  apply product_difference_upperBound R P (clearedForward R L) (pairConstant R) _
  · intro p hp
    have he0 := upperBound_mono R (he p hp) (show -2 * ((L - N : ℕ) : ℤ) ≤ 0 by omega)
    simpa using upperBound_add R he0 (pairConstant_upperBound R p)
  · intro p hp
    exact pairConstant_upperBound R p
  · exact he

theorem reverse_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) :
    LowerBound R ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod)
      (2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, LowerBound R (clearedReverse R L p - (-pairConstant R p))
      (2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hm := hP p hp
    have h := reverseContraction_cleared R L p.1 p.2 (by omega)
    exact lowerBound_mono R (by simpa only [clearedReverse, pairConstant, sub_neg_eq_add] using h)
      (by omega)
  apply product_difference_lowerBound R P (clearedReverse R L) (fun p => -pairConstant R p) _
  · intro p hp
    have he0 := lowerBound_mono R (he p hp) (show 0 ≤ 2 * ((L - N : ℕ) : ℤ) by omega)
    simpa using lowerBound_add R he0 (neg_pairConstant_lowerBound R p)
  · intro p hp
    exact neg_pairConstant_lowerBound R p
  · exact he

theorem forward_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : UpperBound R u a) (hv : UpperBound R v b)
    (hmargin : a - 2 * ((L - N : ℕ) : ℤ) + b < 0) :
    (u * (P.map (clearedForward R L)).prod * v).coeff 0 =
      (u * (P.map (pairConstant R)).prod * v).coeff 0 := by
  have he := forward_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (upperBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedForward R L)).prod * v -
        u * (P.map (pairConstant R)).prod * v =
      u * ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod) * v := by ring
  have h : (u * (P.map (clearedForward R L)).prod * v -
      u * (P.map (pairConstant R)).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem reverse_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : LowerBound R u a) (hv : LowerBound R v b)
    (hmargin : 0 < a + 2 * ((L - N : ℕ) : ℤ) + b) :
    (u * (P.map (clearedReverse R L)).prod * v).coeff 0 =
      (u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 := by
  have he := reverse_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_lowerBound R
    (lowerBound_mul R (lowerBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedReverse R L)).prod * v -
        u * (P.map fun p => -pairConstant R p).prod * v =
      u * ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod) * v := by ring
  have h : (u * (P.map (clearedReverse R L)).prod * v -
      u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem constantTerm_mul_of_nonnegative {p q : LaurentPolynomial R}
    (hp : LowerBound R p 0) (hq : LowerBound R q 0) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hpi := hp i hi
    have hz : q.coeff (-i + 0) = 0 := by
      by_contra h
      have := hq (-i + 0) (Finsupp.mem_support_iff.mpr h)
      omega
    change p.coeff i * q.coeff (-i + 0) = 0
    rw [hz, mul_zero]
  · intro h
    have hp0 := Finsupp.notMem_support_iff.mp h
    simp [hp0]

theorem constantTerm_list_prod_of_nonnegative {α : Type*} (P : List α)
    (f : α → LaurentPolynomial R) (hf : ∀ p ∈ P, LowerBound R (f p) 0) :
    (P.map f).prod.coeff 0 = (P.map fun p => (f p).coeff 0).prod := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons]
    rw [constantTerm_mul_of_nonnegative R (hf p (by simp)) (lowerBound_list_prod R P f hP), ih hP]

theorem multiplier_constantTerm (d : ℕ) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R) ^ d).coeff 0 = (-1 : R) ^ d := by
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa using multiplier_lowerBound R 1
  have hc : ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R).coeff 0 = -1 := by simp
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d) hs, ih, hc, pow_succ]

theorem reverseMonomial_constantTerm (m n k : ℕ) :
    (reverseMonomial R m n k).coeff 0 =
      if k = m then ((negativeCoefficient n k * positiveCoefficient m k : ℤ) : R) else 0 := by
  have he : 2 * ((k : ℤ) - m) = 0 ↔ k = m := by omega
  simp only [reverseMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he]

theorem reverseContraction_constantTerm (L m n : ℕ) (hmL : m < L) :
    (reverseTail R 0 L m n).coeff 0 = (Fock.contractionCoefficient n m : R) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, reverseMonomial_constantTerm]
  rw [Finset.sum_eq_single m]
  · simp [positiveCoefficient, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]
  · intro k hk hkm
    simp [hkm]
  · intro h
    exact (h (Finset.mem_range.mpr hmL)).elim

theorem forward_product_upperBound (L : ℕ) (P : List (ℕ × ℕ)) :
    UpperBound R (P.map fun p => forwardTail R 0 L p.1 p.2).prod
      (-2 * (poleSum P : ℤ)) := by
  induction P with
  | nil => simpa [poleSum] using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    simp only [List.map_cons, List.prod_cons]
    have he : -2 * ((p.1 : ℤ) + p.2 + 1) + -2 * (poleSum P : ℤ) =
        -2 * (poleSum (p :: P) : ℤ) := by rw [poleSum_cons]; push_cast; ring
    rw [← he]
    exact upperBound_mul R (forwardContraction_upperBound R L p.1 p.2) ih

theorem full_forward_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hpole : poleSum P = d + 1) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => forwardTail R 0 L p.1 p.2).prod).coeff 0 = 0 := by
  apply constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (multiplier_upperBound R d) (forward_product_upperBound R L P))
  omega

theorem full_reverse_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hP : ∀ p ∈ P, p.1 < L) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => reverseTail R 0 L p.1 p.2).prod).coeff 0 =
      (-1 : R) ^ d * (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod := by
  have hnonneg : ∀ p ∈ P, LowerBound R (reverseTail R 0 L p.1 p.2) 0 :=
    fun p hp => reverseContraction_lowerBound R L p.1 p.2
  rw [constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d)
    (lowerBound_list_prod R P _ hnonneg), multiplier_constantTerm,
    constantTerm_list_prod_of_nonnegative R P _ hnonneg]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  exact reverseContraction_constantTerm R L p.1 p.2 (hP p hp)

theorem contraction_product_reversal (P : List (ℕ × ℕ)) :
    (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod *
        (-1 : R) ^ poleSum P =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  induction P with
  | nil => simp [poleSum]
  | cons p P ih =>
    have hp : (Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1) =
        -(Fock.contractionCoefficient p.1 p.2 : R) := by
      simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
        congrArg (Int.castRingHom R) (contraction_reversal_sign p.1 p.2)
    simp only [List.map_cons, List.prod_cons, poleSum_cons, List.length_cons]
    rw [pow_add]
    calc
      _ = ((Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1)) *
          ((P.map fun q => (Fock.contractionCoefficient q.2 q.1 : R)).prod * (-1 : R) ^ poleSum P) := by ring
      _ = _ := by rw [hp, ih, pow_succ]; ring

theorem two_poleSum (P : List (ℕ × ℕ)) :
    2 * poleSum P = pairedLeftWeight P + pairedRightWeight P := by
  induction P with
  | nil => simp [poleSum, pairedLeftWeight, pairedRightWeight]
  | cons p P ih =>
    simp only [poleSum_cons, pairedLeftWeight, pairedRightWeight,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem pairedLeftWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedLeftWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedLeftWeight, List.map_cons, List.sum_cons]; omega

theorem pairedRightWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedRightWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedRightWeight, List.map_cons, List.sum_cons]; omega

theorem pairedLeftWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.1 + 1 ≤ pairedLeftWeight P := by
  change 2 * p.1 + 1 ≤ (P.map fun q => 2 * q.1 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem pairedRightWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.2 + 1 ≤ pairedRightWeight P := by
  change 2 * p.2 + 1 ≤ (P.map fun q => 2 * q.2 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem cutoff_partial_replacements (L e W w d : ℕ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + W ≤ 2 * L)
    (v : LaurentPolynomial R)
    (hvUpper : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hvLower : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff 0) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff 0) := by
  classical
  by_cases hP : P = []
  · subst P
    simp [poleSum]
  have hleftPos := pairedLeftWeight_positive hP
  have hrightPos := pairedRightWeight_positive hP
  have hpoles := two_poleSum P
  let A := (pairedLeftWeight P - 1) / 2
  let B := (pairedRightWeight P - 1) / 2
  have hA : A < L := by dsimp [A]; omega
  have hB : B < L := by dsimp [B]; omega
  have hPA : ∀ p ∈ P, p.1 ≤ A := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    dsimp [A]
    omega
  have hPB : ∀ p ∈ P, p.2 ≤ B := by
    intro p hp
    have h := pairedRightWeight_mem hp
    dsimp [B]
    omega
  constructor
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => forwardTail R 0 L p.1 p.2) d hpole]
    apply forward_products_constantTerm R L B P hB hPB
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      (2 * ((d - poleSum P : ℕ) : ℤ)) ((e : ℤ) - (w - pairedLeftWeight P : ℕ))
      (multiplier_upperBound R _) hvUpper
    dsimp [A, B] at *
    omega
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => reverseTail R 0 L p.1 p.2) d hpole]
    apply reverse_products_constantTerm R L A P hA hPA
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      0 (-(e : ℤ) - (w - pairedLeftWeight P : ℕ)) (multiplier_lowerBound R _) hvLower
    dsimp [A, B] at *
    omega

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.LaurentExterior
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem degreeBound_add {dir a : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q a) :
    DegreeBound R dir (p + q) a := by
  intro n hn
  have h : n ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hn)
  rcases Finset.mem_union.mp h with hn | hn
  · exact hp n hn
  · exact hq n hn

theorem degreeBound_mul {dir a b : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q b) :
    DegreeBound R dir (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by
      intro he
      subst n
      rw [mul_add] at h
      omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R)
    (dir a : ℤ) (hf : ∀ i ∈ s, DegreeBound R dir (f i) a) :
    DegreeBound R dir (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    exact h (hf i hi n (Finsupp.mem_support_iff.mpr hni))
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_zsmul {dir a : ℤ} {p : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (z : ℤ) : DegreeBound R dir (z • p) a := by
  intro n hn
  apply hp n
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have h : (z • p).coeff n = 0 := by
    change z • p.coeff n = 0
    rw [hz, smul_zero]
  exact (Finsupp.mem_support_iff.mp hn) h

theorem degreeBound_monomial (dir : ℤ) (c : R) (n a : ℤ) (hn : dir * n ≤ a) :
    DegreeBound R dir (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have he : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  simpa only [he] using hn

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M] [Module (LaurentPolynomial R) M]

theorem exteriorWeight_union (ω : ι → ℤ) {I J : Finset ι} (hIJ : Disjoint I J) :
    exteriorWeight ω (I ∪ J) = exteriorWeight ω I + exteriorWeight ω J := by
  exact Finset.sum_union hIJ

theorem exteriorBound_add (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a y) :
    ExteriorBound R b dir ω a (x + y) := by
  intro I
  simp only [map_add, Finsupp.add_apply]
  exact degreeBound_add R (hx I) (hy I)

theorem exteriorBound_sum (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {κ : Type*} (s : Finset κ)
    (f : κ → ExteriorAlgebra (LaurentPolynomial R) M)
    (hf : ∀ k ∈ s, ExteriorBound R b dir ω a (f k)) :
    ExteriorBound R b dir ω a (∑ k ∈ s, f k) := by
  intro I
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact degreeBound_sum R s (fun k => b.ExteriorAlgebra.repr (f k) I) dir _
    (fun k hk => hf k hk I)

theorem exteriorBound_zsmul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (z : ℤ) : ExteriorBound R b dir ω a (z • x) := by
  intro I
  simp only [map_zsmul, Finsupp.smul_apply]
  exact degreeBound_zsmul R (hx I) z

theorem exteriorBound_scalar_basis (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) (I : Finset ι) (c : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a)) :
    ExteriorBound R b dir ω a (c • b.ExteriorAlgebra I) := by
  classical
  intro J
  by_cases hIJ : I = J
  · subst J
    simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      ite_true, smul_eq_mul, mul_one] using hc
  · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      hIJ, ite_false, smul_eq_mul, mul_zero]
    exact degreeBound_zero R dir _

theorem exteriorBasis_product (b : Module.Basis ι (LaurentPolynomial R) M)
    {I J : Finset ι} (hIJ : Disjoint I J) :
    ∃ ε : ℤˣ, b.ExteriorAlgebra I * b.ExteriorAlgebra J = ε • b.ExteriorAlgebra (I ∪ J) := by
  have hd : Disjoint (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := hIJ
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using ExteriorAlgebra.basis_mul_of_disjoint b
      (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hd

theorem exteriorBound_scalar_basis_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a a' : ℤ) (I J : Finset ι)
    (c d : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a))
    (hd : DegreeBound R dir d (exteriorWeight ω J + a')) :
    ExteriorBound R b dir ω (a + a')
      ((c • b.ExteriorAlgebra I) * (d • b.ExteriorAlgebra J)) := by
  classical
  by_cases hIJ : Disjoint I J
  · obtain ⟨ε, hε⟩ := exteriorBasis_product R b hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hε, Units.smul_def, smul_comm]
    apply exteriorBound_zsmul R b dir ω (a + a') _ (ε : ℤ)
    apply exteriorBound_scalar_basis R b dir ω (a + a') (I ∪ J) (c * d)
    have hp := degreeBound_mul R hc hd
    have he : exteriorWeight ω I + a + (exteriorWeight ω J + a') =
        exteriorWeight ω (I ∪ J) + (a + a') := by
      rw [exteriorWeight_union ω hIJ]
      ring
    simpa only [he] using hp
  · have hz : b.ExteriorAlgebra I * b.ExteriorAlgebra J = 0 := by
      exact ExteriorAlgebra.basis_mul_of_not_disjoint b
        (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hz, smul_zero]
    exact exteriorBound_zero R b dir ω (a + a')

theorem exteriorBound_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) {a a' : ℤ} {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a' y) :
    ExteriorBound R b dir ω (a + a') (x * y) := by
  classical
  have hex (z : ExteriorAlgebra (LaurentPolynomial R) M) : z =
      ∑ I ∈ (b.ExteriorAlgebra.repr z).support,
        b.ExteriorAlgebra.repr z I • b.ExteriorAlgebra I := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.ExteriorAlgebra.linearCombination_repr z).symm
  rw [hex x, hex y, Finset.sum_mul]
  apply exteriorBound_sum R b dir ω (a + a')
  intro I hI
  rw [Finset.mul_sum]
  apply exteriorBound_sum R b dir ω (a + a')
  intro J hJ
  exact exteriorBound_scalar_basis_mul R b dir ω a a' I J _ _ (hx I) (hy J)

theorem sourceBound_add {a : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R a y) : SourceBound R a (x + y) :=
  ⟨exteriorBound_add R _ _ _ _ hx.1 hy.1, exteriorBound_add R _ _ _ _ hx.2 hy.2⟩

theorem sourceBound_sum {κ : Type*} (s : Finset κ) (f : κ → Fock (LaurentPolynomial R))
    (a : ℤ) (hf : ∀ i ∈ s, SourceBound R a (f i)) : SourceBound R a (∑ i ∈ s, f i) :=
  ⟨exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).1),
    exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).2)⟩

theorem sourceBound_mul {a b : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R b y) : SourceBound R (a + b) (x * y) := by
  refine ⟨?_, exteriorBound_mul R _ _ _ hx.2 hy.2⟩
  simpa only [neg_add] using exteriorBound_mul R _ _ _ hx.1 hy.1

theorem sourceBound_one : SourceBound R 0 1 := by
  have he : (colourParticleBasis R).ExteriorAlgebra ∅ = 1 := by
    exact (Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R) _ ∅).trans (by simp)
  have hbound (dir : ℤ) (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
      ExteriorBound R (colourParticleBasis R) dir ω 0 1 := by
    have hc : DegreeBound R dir (1 : LaurentPolynomial R) (exteriorWeight ω ∅ + 0) := by
      simpa only [exteriorWeight, Finset.sum_empty, zero_add,
        map_one, LaurentPolynomial.T_zero, one_mul] using
          degreeBound_monomial R dir 1 0 0 (by simp)
    simpa only [one_smul, he] using
      exteriorBound_scalar_basis R (colourParticleBasis R) dir ω 0 ∅ 1 hc
  exact ⟨by simpa only [neg_zero] using hbound 1 leftGrade, hbound (-1) rightGrade⟩

theorem colourBasis_left_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inl k)} =
      TwoColour.left (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator]

theorem colourBasis_right_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inr k)} =
      TwoColour.right (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator]

theorem sourceBound_left_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -a ≤ e ∧ e ≤ 2 * (k : ℤ) + 1 - a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.left (LaurentPolynomial R) k) := by
  rw [← colourBasis_left_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, one_mul]
    omega
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex, zero_add]
    omega

theorem sourceBound_right_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -(2 * (k : ℤ) + 1) - a ≤ e ∧ e ≤ -a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.right (LaurentPolynomial R) k) := by
  rw [← colourBasis_right_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, zero_add, one_mul]
    exact he.2
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex]
    omega

theorem sourceBound_left (k : ℕ) : SourceBound R 0 (TwoColour.left (LaurentPolynomial R) k) := by
  simpa using sourceBound_left_monomial R k 0 1 0 (by omega)

theorem sourceBound_right (k : ℕ) : SourceBound R 0 (TwoColour.right (LaurentPolynomial R) k) := by
  simpa using sourceBound_right_monomial R k 0 1 0 (by omega)

theorem sourceBound_kernel (L : ℕ) : SourceBound R 0 (TwoColour.kernel (LaurentPolynomial R) L) := by
  induction L with
  | zero => simpa using sourceBound_one R
  | succ L ih =>
    rw [TwoColour.kernel_succ]
    have hp : SourceBound R 0
        (TwoColour.left (LaurentPolynomial R) L * TwoColour.right (LaurentPolynomial R) L) := by
      simpa only [zero_add] using sourceBound_mul R (sourceBound_left R L) (sourceBound_right R L)
    simpa only [zero_add, TwoColour.factor] using
      sourceBound_mul R (sourceBound_add R (sourceBound_one R) hp) ih

theorem sourceBound_scaledSymbol (L m : ℕ) :
    SourceBound R (2 * (m : ℤ) + 1) (scaledSymbol R L m) := by
  unfold scaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_left_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_right_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)

theorem sourceBound_unscaledSymbol (L m : ℕ) : SourceBound R 0 (unscaledSymbol R L m) := by
  unfold unscaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_left_monomial R k 0 (positiveCoefficient m k : R) 0 (by omega)
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_right_monomial R k 0 (negativeCoefficient m k : R) 0 (by omega)

theorem sourceBound_sourceSymbol (L : ℕ) (i : ℕ ⊕ ℕ) :
    SourceBound R (sourceWeight i) (sourceSymbol R L i) := by
  cases i with
  | inl m => exact sourceBound_scaledSymbol R L m
  | inr m => exact sourceBound_unscaledSymbol R L m

theorem sourceBound_product (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum (A.map (sourceSymbol R L)).prod := by
  induction A with
  | nil => simpa using sourceBound_one R
  | cons a A ih =>
    simpa only [List.map_cons, List.sum_cons, List.prod_cons] using
      sourceBound_mul R (sourceBound_sourceSymbol R L a) ih

theorem sourceBound_remainder (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum
      ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L) := by
  simpa only [add_zero] using
    sourceBound_mul R (sourceBound_product R L A) (sourceBound_kernel R L)

theorem colour_images_disjoint (I J : Finset ℕ) :
    Disjoint (I.image fun i => toLex (Sum.inl i : ℕ ⊕ ℕ))
      (J.image fun j => toLex (Sum.inr j : ℕ ⊕ ℕ)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx'
  have h := congrArg ofLex he
  cases h

theorem exteriorWeight_left_colourIndex (I J : Finset ℕ) :
    exteriorWeight leftGrade (colourIndex I J) = (doubledEnergy I : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [leftGrade, ofLex_toLex, Finset.sum_const_zero, add_zero,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem exteriorWeight_right_colourIndex (I J : Finset ℕ) :
    exteriorWeight rightGrade (colourIndex I J) = (doubledEnergy J : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [rightGrade, ofLex_toLex, Finset.sum_const_zero, zero_add,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    UpperBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
    LowerBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  have h := sourceBound_remainder R L A
  constructor
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.1 (colourIndex I J) n hn'
    rw [exteriorWeight_left_colourIndex] at he
    simpa only [one_mul, sub_eq_add_neg] using he
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.2 (colourIndex I J) n hn'
    rw [exteriorWeight_right_colourIndex] at he
    omega

theorem normal_remainder_kernel (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L) =
      (A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L := by
  rw [TwoColour.normalList_kernel]
  congr 1
  unfold TwoColour.colouredProduct
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  cases i <;> rfl

theorem normal_remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    let p := (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J)
    UpperBound R p ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
      LowerBound R p (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  dsimp only
  rw [normal_remainder_kernel]
  exact remainder_coefficient_bounds R L A I J

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.KernelScaling
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem dilationBy_colour_generator (ω : (ℕ ⊕ₗ ℕ) → ℤ) (i : ℕ ⊕ₗ ℕ) :
    dilationBy R ω (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (ω i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  simp only [dilationBy, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, dilationParticleBy, Module.Basis.constr_basis, map_smul]

theorem dilationBy_colour_word (ω : (ℕ ⊕ₗ ℕ) → ℤ) (A : List (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (A.map fun i => ExteriorAlgebra.ι R (colourParticles R i)).prod =
      LaurentPolynomial.T (R := R) (A.map ω).sum •
        (A.map fun i => ExteriorAlgebra.ι (LaurentPolynomial R)
          (colourParticles (LaurentPolynomial R) i)).prod := by
  induction A with
  | nil => simp
  | cons i A ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      dilationBy_colour_generator, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, LaurentPolynomial.T_add]
    congr 1
    ring

theorem dilationBy_colourBasis (ω : (ℕ ⊕ₗ ℕ) → ℤ) (I : Finset (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (colourBasis R I) =
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
        colourBasis (LaurentPolynomial R) I := by
  change dilationBy R ω ((colourParticles R).ExteriorAlgebra I) =
    LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
      (colourParticles (LaurentPolynomial R)).ExteriorAlgebra I
  rw [Fock.exteriorBasis_eq_sorted_prod R,
    Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R), dilationBy_colour_word]
  have hs : exteriorWeight ω I = (I.sort.map ω).sum := by
    simpa only [exteriorWeight, Finset.sort_toFinset] using
      List.sum_toFinset ω (I.sort_nodup (· ≤ ·))
  rw [← hs]

theorem dilationBy_coefficient (ω : (ℕ ⊕ₗ ℕ) → ℤ) (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I) := by
  let f : Fock R →ₗ[R] LaurentPolynomial R :=
    (Finsupp.lapply I).comp
      (((colourBasis (LaurentPolynomial R)).repr.toLinearMap.restrictScalars R).comp
        (dilationBy R ω).toLinearMap)
  let g : Fock R →ₗ[R] LaurentPolynomial R :=
    (LinearMap.mulRight R (LaurentPolynomial.T (R := R) (exteriorWeight ω I))).comp
      ((Algebra.linearMap R (LaurentPolynomial R)).comp ((colourBasis R).coord I))
  have hfg : f = g := by
    apply (colourBasis R).ext
    intro J
    change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω (colourBasis R J)) I =
      algebraMap R (LaurentPolynomial R) ((colourBasis R).repr (colourBasis R J) I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I)
    rw [dilationBy_colourBasis]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
    by_cases hJI : J = I
    · subst J
      simp
    · simp [hJI]
  have he := LinearMap.congr_fun hfg x
  change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
    algebraMap R (LaurentPolynomial R) ((colourBasis R).repr x I) *
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) at he
  simpa only [LaurentPolynomial.C_eq_algebraMap] using he

theorem dilation_colour_generator (i : ℕ ⊕ₗ ℕ) :
    dilation R (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (balanceGrade i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) :=
  dilationBy_colour_generator R balanceGrade i

theorem dilation_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilation R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight balanceGrade I) :=
  dilationBy_coefficient R balanceGrade x I

theorem shifted_dilation_generator (i : ℕ ⊕ₗ ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) •
        dilation R (c • ExteriorAlgebra.ι R (colourParticles R i)) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a)) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  rw [map_smul, dilation_colour_generator]
  have htower (u : LaurentPolynomial R) (z : Fock (LaurentPolynomial R)) :
      c • (u • z) = (LaurentPolynomial.C c * u) • z := by
    have hc : c • u = LaurentPolynomial.C c * u := by
      rw [Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]
    calc
      _ = (c • u) • z := (smul_assoc c u z).symm
      _ = _ := by rw [hc]
  rw [htower, smul_smul]
  have hs : LaurentPolynomial.T (R := R) (-a) *
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i)) =
      LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a) := by
    calc
      _ = LaurentPolynomial.C c *
          (LaurentPolynomial.T (R := R) (-a) * LaurentPolynomial.T (R := R) (balanceGrade i)) := by ring
      _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega
  rw [hs]

theorem shifted_dilation_left (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.left R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1 - a)) •
        TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inl k)) a c

theorem shifted_dilation_right (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.right R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1) - a)) •
        TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inr k)) a c

theorem dilation_left (k : ℕ) :
    dilation R (TwoColour.left R k) =
      LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1) • TwoColour.left (LaurentPolynomial R) k := by
  simpa using shifted_dilation_left R k 0 1

theorem dilation_right (k : ℕ) :
    dilation R (TwoColour.right R k) =
      LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1)) • TwoColour.right (LaurentPolynomial R) k := by
  simpa using shifted_dilation_right R k 0 1

theorem dilation_kernel (L : ℕ) :
    dilation R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    congr 1
    simp only [TwoColour.factor, map_add, map_one, map_mul, dilation_left, dilation_right,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, one_smul]

theorem scaledSymbol_eq_dilation (L m : ℕ) :
    scaledSymbol R L m = LaurentPolynomial.T (R := R) (-(2 * (m : ℤ) + 1)) •
      dilation R (plainSymbol R L m) := by
  unfold scaledSymbol plainSymbol
  simp only [TwoColour.createVector_left, TwoColour.createVector_right,
    map_add, map_sum, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have he : 2 * ((k : ℤ) - m) = 2 * (k : ℤ) + 1 - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledPositive, he] using
      (shifted_dilation_left R k (2 * (m : ℤ) + 1) (positiveCoefficient m k : R)).symm
  · apply Finset.sum_congr rfl
    intro k hk
    have he : -2 * ((k : ℤ) + m + 1) = -(2 * (k : ℤ) + 1) - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledNegative, he] using
      (shifted_dilation_right R k (2 * (m : ℤ) + 1) (negativeCoefficient m k : R)).symm

theorem scaledProduct_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod = LaurentPolynomial.T (R := R) (-wordWeight A) •
      dilation R (A.map (plainSymbol R L)).prod := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [List.map_cons, List.prod_cons, scaledSymbol_eq_dilation, ih, map_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      wordWeight_cons]
    congr 2
    ring

theorem scaledKernelWord_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      LaurentPolynomial.T (R := R) (-wordWeight A) •
        dilation R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
  rw [scaledProduct_eq_dilation, smul_mul_assoc, map_mul, dilation_kernel]

theorem balanceGrade_colourIndex (I J : Finset ℕ) :
    exteriorWeight balanceGrade (colourIndex I J) =
      (doubledEnergy I : ℤ) - (doubledEnergy J : ℤ) := by
  simp only [exteriorWeight, balanceGrade, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (exteriorWeight_left_colourIndex I J)
    (exteriorWeight_right_colourIndex I J)

theorem scaledKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
          ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
            (colourIndex I J)) *
        LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J - wordWeight A) := by
  rw [scaledKernelWord_eq_dilation, map_smul, Finsupp.smul_apply, smul_eq_mul,
    dilation_coefficient, balanceGrade_colourIndex]
  calc
    _ = LaurentPolynomial.C _ *
        (LaurentPolynomial.T (R := R) (-wordWeight A) *
          LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J)) := by ring
    _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega

theorem constantEmbedding_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (constantEmbedding R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) := by
  simpa only [exteriorWeight, Finset.sum_const_zero, LaurentPolynomial.T_zero, mul_one] using
    dilationBy_coefficient R (fun _ => 0) x I

theorem constantEmbedding_left (k : ℕ) :
    constantEmbedding R (TwoColour.left R k) = TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inl k))

theorem constantEmbedding_right (k : ℕ) :
    constantEmbedding R (TwoColour.right R k) = TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inr k))

theorem constantEmbedding_kernel (L : ℕ) :
    constantEmbedding R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    simp only [TwoColour.factor, map_add, map_one, map_mul,
      constantEmbedding_left, constantEmbedding_right]

theorem constantEmbedding_plainSymbol (L m : ℕ) :
    constantEmbedding R (plainSymbol R L m) = unscaledSymbol R L m := by
  have hc (c : R) (z : Fock (LaurentPolynomial R)) :
      LaurentPolynomial.C c • z = c • z := by
    simpa only [LaurentPolynomial.C_eq_algebraMap] using
      IsScalarTower.algebraMap_smul (LaurentPolynomial R) c z
  simp only [plainSymbol, unscaledSymbol, TwoColour.createVector_left,
    TwoColour.createVector_right, map_add, map_sum, map_smul,
    constantEmbedding_left, constantEmbedding_right, hc]

theorem constantKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
        ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
          (colourIndex I J)) := by
  have he : (A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      constantEmbedding R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
    simp only [map_mul, map_list_prod, List.map_map, Function.comp_def,
      constantEmbedding_plainSymbol, constantEmbedding_kernel]
  rw [he, constantEmbedding_coefficient]

theorem plainProduct_kernel (L : ℕ) (A : Index L) :
    kernel R L (Pi.single A 1) =
      (A.val.sort.map (plainSymbol R L)).prod * TwoColour.kernel R L := by
  rw [kernel, realize_single, one_smul, substitution_basis]
  congr 1
  unfold TwoColour.colouredProduct sourceWord
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  rfl

theorem wordWeight_eq_natSum (A : List ℕ) :
    wordWeight A = ((A.map fun m : ℕ => 2 * m + 1).sum : ℤ) := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [wordWeight_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ih]

theorem wordWeight_sort (I : Finset ℕ) : wordWeight I.sort = (doubledEnergy I : ℤ) := by
  rw [wordWeight_eq_natSum]
  apply congrArg (fun n : ℕ => (n : ℤ))
  simpa only [Finset.sort_toFinset, doubledEnergy] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

theorem scaledMatrix_eq_monomial (L : ℕ) (A I J : Index L) :
    scaledMatrix R L A I J =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) *
        LaurentPolynomial.T (R := R)
          ((doubledEnergy I.val : ℤ) - doubledEnergy J.val - doubledEnergy A.val) := by
  rw [scaledMatrix, scaledKernelWord_coefficient, wordWeight_sort, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast, mul_assoc]

theorem unscaledMatrix_eq_constant (L : ℕ) (A I J : Index L) :
    (dualSign J.val : LaurentPolynomial R) *
        (colourBasis (LaurentPolynomial R)).repr
          ((A.val.sort.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
          (colourIndex I.val J.val) =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) := by
  rw [constantKernelWord_coefficient, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast]

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.Matching
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable {α : Type*}

theorem term_length {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    t.remaining.length + 2 * t.pairs.length = A.length + B.length := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.length_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := List.length_eraseIdx_add_one j.isLt
      simp only [paired, List.length_cons]
      omega

theorem weight_eraseIdx (ν : α → ℕ) (B : List α) (j : Fin B.length) :
    weight ν (B.eraseIdx j) + (2 * ν B[j] + 1) = weight ν B := by
  induction B with
  | nil => exact Fin.elim0 j
  | cons b B ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, weight_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => 2 * ν b + 1 + n) (ih j)

theorem term_energy (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    2 * pole ν t + weight ν t.remaining = weight ν A + weight ν B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp [pole]
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [pole_unmatched, unmatched_remaining, weight_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := weight_eraseIdx ν B j
      simp only [pole_paired, paired_remaining, weight_cons]
      omega

theorem sum_map_eraseIdx (w : α → ℕ) (A : List α) (j : Fin A.length) :
    ((A.eraseIdx j).map w).sum + w A[j] = (A.map w).sum := by
  induction A with
  | nil => exact Fin.elim0 j
  | cons a A ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => w a + n) (ih j)

theorem term_weight_conservation (w : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    (t.remaining.map w).sum + (t.pairs.map fun p => w p.1 + w p.2).sum =
      (A.map w).sum + (B.map w).sum := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.map_cons, List.sum_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := sum_map_eraseIdx w B j
      simp only [paired, List.map_cons, List.sum_cons]
      omega

theorem pair_mem_sources {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) {p : α × α} (hp : p ∈ t.pairs) : p.1 ∈ A ∧ p.2 ∈ B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp at hp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs hp
      exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      change p ∈ (a, B[j]) :: s.pairs at hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact ⟨by simp, List.getElem_mem j.isLt⟩
      · have h := ih hs hp
        exact ⟨List.mem_cons_of_mem _ h.1, List.eraseIdx_subset h.2⟩

theorem length_le_weight (ν : α → ℕ) (A : List α) : A.length ≤ weight ν A := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.length_cons, weight_cons]; omega

theorem incomplete_pole_bound (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) (hparity : Even (A.length + B.length))
    (hne : t.remaining ≠ []) :
    pole ν t ≤ (weight ν A + weight ν B) / 2 - 1 := by
  have hc := term_length ht
  have he := term_energy ν ht
  have hw := length_le_weight ν t.remaining
  have hn := List.length_pos_iff.mpr hne
  rw [Nat.even_iff] at hparity
  omega

variable (R : Type*) [CommRing R]

theorem term_parity {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    (-1 : R) ^ t.remaining.length = (-1 : R) ^ (A.length + B.length) := by
  have h := term_length ht
  calc
    _ = (-1 : R) ^ t.remaining.length * ((-1 : R) ^ 2) ^ t.pairs.length := by simp
    _ = (-1 : R) ^ (t.remaining.length + 2 * t.pairs.length) := by
      rw [← pow_mul, ← pow_add]
    _ = _ := by rw [h]

theorem evaluate_append (κ : α → α → R) (u v : α → OneParticle R)
    (T U : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T ++ U) x =
      evaluate R κ u v T x + evaluate R κ u v U x := by
  simp [evaluate]

theorem evaluate_paired (κ : α → α → R) (u v : α → OneParticle R)
    (a b : α) (s : ℕ) (T : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T.map (paired a b s)) x =
      ((-1 : R) ^ s * κ a b) • evaluate R κ u v T x := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, evaluate_cons, coefficient_paired, paired_remaining,
      smul_add, smul_smul, ih]

theorem evaluate_unmatched (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (T : List (Term α)) (s : R)
    (h : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s) (x : Fock R) :
    evaluate R κ u v (T.map (unmatched a)) x =
      Fock.createVector R (u a) (evaluate R κ u v T x) +
        s • evaluate R κ u v T (Fock.contractVector R (v a) x) := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have ht := h t (by simp)
    have hT : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, evaluate_cons, coefficient_unmatched, unmatched_remaining,
      Fock.normalList_cons, List.length_map, ht]
    rw [ih hT]
    simp only [map_add, map_smul, smul_add, smul_smul]
    module

theorem evaluate_flatten (κ : α → α → R) (u v : α → OneParticle R)
    (T : List (List (Term α))) (x : Fock R) :
    evaluate R κ u v T.flatten x =
      (T.map fun t => evaluate R κ u v t x).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [evaluate_append, ih]

theorem evaluate_terms_cons (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (A B : List α) (x : Fock R) :
    evaluate R κ u v (terms (a :: A) B) x =
      Fock.createVector R (u a) (evaluate R κ u v (terms A B) x) +
        (-1 : R) ^ (A.length + B.length) •
          evaluate R κ u v (terms A B) (Fock.contractVector R (v a) x) +
      ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
        evaluate R κ u v (terms A (B.eraseIdx j)) x := by
  classical
  rw [terms, evaluate_append, evaluate_unmatched R κ u v a _ _
    (fun t ht => term_parity R ht), evaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, evaluate_paired]

theorem contract_normalList_map (u v : α → OneParticle R) (d : OneParticle R)
    (B : List α) (x : Fock R) :
    Fock.contractVector R d (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      (∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x) +
      (-1 : R) ^ B.length •
        Fock.normalList R (B.map fun a => (u a, v a)) (Fock.contractVector R d x) := by
  have h := Fock.contractVector_normalList R d (B.map fun a => (u a, v a)) x
  rw [Fock.wickDerivative_eq_sum] at h
  have hs :
      (∑ j : Fin (B.map fun a => (u a, v a)).length,
        ((-1 : R) ^ (j : ℕ) *
          Fock.coordinateDual R d (B.map fun a => (u a, v a))[j].1) •
          Fock.normalList R ((B.map fun a => (u a, v a)).eraseIdx j) x) =
      ∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x := by
    apply Fintype.sum_equiv (finCongr (show
      (B.map fun a => (u a, v a)).length = B.length by simp))
    intro j
    simp [Fin.getElem_fin, List.getElem_map, List.eraseIdx_map]
  rw [hs] at h
  simpa only [List.length_map] using h

theorem normalList_product (u v : α → OneParticle R) (A B : List α) (x : Fock R) :
    Fock.normalList R (A.map fun a => (u a, v a))
        (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      evaluate R (fun a b => Fock.coordinateDual R (v a) (u b)) u v (terms A B) x := by
  classical
  induction A generalizing B x with
  | nil => simp [terms, evaluate, coefficient]
  | cons a A ih =>
    rw [evaluate_terms_cons]
    simp only [List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contract_normalList_map]
    simp only [map_add, map_sum, map_smul, Finset.smul_sum, smul_add, smul_smul]
    simp only [ih]
    simp only [pow_add, mul_assoc]
    module

section ChangeForm

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem alternatingPart_isAlt (B : LinearMap.BilinForm R M) :
    (alternatingPart R B).IsAlt := by
  intro x
  exact sub_self (B x x)

variable {N : Type*} [AddCommGroup N] [Module R N]

theorem twist_ι_mul (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (m : M) (x : ExteriorAlgebra R M) :
    twist R B hB (ExteriorAlgebra.ι R m * x) =
      ExteriorAlgebra.ι R m * twist R B hB x +
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B m)
          (twist R B hB x) := by
  simp only [twist, CliffordAlgebra.changeForm_ι_mul, LinearMap.neg_apply,
    map_neg, sub_neg_eq_add]

end ChangeForm

end Lemmata.FockCircuits.Matching

end

-- module Lemmata.FockCircuits.NormalSymbol
section
set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem normalPair_ι_mul (a : OneParticle R × OneParticle R)
    (x : ExteriorAlgebra R (OneParticle R × OneParticle R)) :
    normalPair R (ExteriorAlgebra.ι R a * x) = normalStep R a (normalPair R x) := by
  unfold normalPair
  rw [CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]

theorem normalPair_word (L : List (OneParticle R × OneParticle R)) :
    normalPair R (L.map (ExteriorAlgebra.ι R)).prod =
      (normalList R L, (-1 : R) ^ L.length • normalList R L) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, normalPair_ι_mul, ih]
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change createVector R a.1 (normalList R L x) +
        (-1 : R) ^ L.length • normalList R L (contractVector R a.2 x) = _
      rfl
    · apply LinearMap.ext
      intro x
      change -createVector R a.1 (((-1 : R) ^ L.length) • normalList R L x) -
        normalList R L (contractVector R a.2 x) = _
      simp only [normalList_cons, List.length_cons, LinearMap.smul_apply,
        map_smul, smul_add, smul_smul, pow_succ, mul_neg, mul_one, neg_smul]
      match_scalars <;>
        rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
        simp [hsign]

theorem normalSymbol_word (L : List (OneParticle R × OneParticle R)) :
    normalSymbol R (L.map (ExteriorAlgebra.ι R)).prod = normalList R L := by
  change (normalPair R (L.map (ExteriorAlgebra.ι R)).prod).1 = _
  rw [normalPair_word]

theorem normalList_one (L : List (OneParticle R × OneParticle R)) :
    normalList R L 1 = (L.map fun a => ExteriorAlgebra.ι R a.1).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [normalList_cons, contractVector_one, map_zero, smul_zero,
      add_zero, ih, createVector_apply, List.map_cons, List.prod_cons]

theorem augmentation_normalList_one (L : List (OneParticle R × OneParticle R)) :
    augmentation R (normalList R L 1) = if L = [] then 1 else 0 := by
  rw [normalList_one]
  cases L with
  | nil => simp
  | cons a L => simp only [List.map_cons, List.prod_cons, map_mul,
      augmentation_ι, zero_mul, List.cons_ne_nil, ite_false]

theorem augmentation_basis (I : Finset ℕ) :
    augmentation R (basis R I) = if I = ∅ then 1 else 0 := by
  classical
  by_cases hI : I = ∅
  · subst I
    simp
  have hsort : I.sort ≠ [] := by
    intro hs
    have hc : I.card = 0 := by
      simpa only [Finset.length_sort, List.length_nil] using congrArg List.length hs
    exact hI (Finset.card_eq_zero.mp hc)
  obtain ⟨i, A, hA⟩ := List.exists_cons_of_ne_nil hsort
  rw [basis_eq_sorted_prod, hA, List.map_cons, List.prod_cons, map_mul]
  simp only [generator, augmentation_ι, zero_mul, hI, ite_false]

theorem augmentation_eq_basis_empty (x : Fock R) :
    augmentation R x = (basis R).repr x ∅ := by
  have he : (augmentation R).toLinearMap = (basis R).coord ∅ := by
    apply (basis R).ext
    intro I
    change augmentation R (basis R I) = (basis R).repr (basis R I) ∅
    rw [Module.Basis.repr_self_apply]
    exact augmentation_basis R I
  exact LinearMap.congr_fun he x

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.ExteriorMatching
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {α : Type*}

theorem word_eq_ιMulti (x : α → M) (A : List α) :
    word R x A = ExteriorAlgebra.ιMulti R A.length (fun j => x A[j]) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold word
  simp only [Fin.getElem_fin]
  exact congrArg List.prod
    (List.ofFn_getElem_eq_map A (fun a => ExteriorAlgebra.ι R (x a))).symm

theorem word_block_exchange (x : α → M) (A C : List α) :
    word R x A * word R x C =
      ((-1 : ℤˣ) ^ (A.length * C.length)) • (word R x C * word R x A) := by
  simp only [word_eq_ιMulti]
  simpa only [Nat.mul_comm] using
    Lemmata.FockCircuits.Port433.multi_anticomm R (fun j : Fin A.length => x A[j])
      (fun j : Fin C.length => x C[j])

theorem contract_word (x : α → M) (d : Module.Dual R M) (A : List α) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A) =
      ∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * d (x A[j])) •
        word R x (A.eraseIdx j) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [word_cons, CliffordAlgebra.contractLeft_ι_mul, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ, word_cons, Finset.mul_sum,
      Algebra.mul_smul_comm, pow_succ, mul_neg, neg_mul, mul_one, neg_smul,
      Finset.sum_neg_distrib]
    module

theorem contract_word_mul_of_zero (x : α → M) (d : Module.Dual R M)
    (A : List α) (y : ExteriorAlgebra R M) (hA : ∀ a ∈ A, d (x a) = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A * y) =
      (-1 : R) ^ A.length •
        (word R x A * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d y) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : d (x a) = 0 := hA a (by simp)
    have hA' : ∀ b ∈ A, d (x b) = 0 := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    simp only [word_cons, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
      ha, zero_smul, zero_sub, ih hA', List.length_cons,
      Algebra.mul_smul_comm, pow_succ, mul_neg, mul_one, neg_smul]

theorem twist_word_of_zero (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A : List α) (hA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0) :
    twist R B hB (word R x A) = word R x A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hAA : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hA a (by simp) b (List.mem_cons_of_mem _ hb)
    rw [word_cons, twist_ι_mul, ih hAA, contract_word]
    have hz : (∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * B (x a) (x A[j])) •
        word R x (A.eraseIdx j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [haA A[j] (List.getElem_mem j.isLt), mul_zero, zero_smul]
    rw [hz, add_zero]

theorem exteriorEvaluate_append (κ : α → α → R) (x : α → M)
    (T U : List (Term α)) :
    exteriorEvaluate R κ x (T ++ U) = exteriorEvaluate R κ x T + exteriorEvaluate R κ x U := by
  simp [exteriorEvaluate]

theorem exteriorEvaluate_unmatched (κ : α → α → R) (x : α → M)
    (a : α) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (unmatched a)) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_unmatched,
      unmatched_remaining, word_cons, ih, mul_add, Algebra.mul_smul_comm]

theorem exteriorEvaluate_paired (κ : α → α → R) (x : α → M)
    (a b : α) (s : ℕ) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (paired a b s)) =
      ((-1 : R) ^ s * κ a b) • exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_paired,
      paired_remaining, smul_add, smul_smul, ih]

theorem exteriorEvaluate_flatten (κ : α → α → R) (x : α → M)
    (T : List (List (Term α))) :
    exteriorEvaluate R κ x T.flatten = (T.map fun t => exteriorEvaluate R κ x t).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [exteriorEvaluate_append, ih]

theorem exteriorEvaluate_terms_cons (κ : α → α → R) (x : α → M)
    (a : α) (A B : List α) :
    exteriorEvaluate R κ x (terms (a :: A) B) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x (terms A B) +
        ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
          exteriorEvaluate R κ x (terms A (B.eraseIdx j)) := by
  rw [terms, exteriorEvaluate_append, exteriorEvaluate_unmatched, exteriorEvaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, exteriorEvaluate_paired]

theorem twist_word_product (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    twist R B hB (word R x A * word R x C) =
      exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) := by
  classical
  induction A generalizing C with
  | nil => simp [terms, exteriorEvaluate, coefficient, twist_word_of_zero R B hB x C hCC]
  | cons a A ih =>
    have hAA' : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hAA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hAA a (by simp) b (List.mem_cons_of_mem _ hb)
    have hcomm : twist R B hB
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (word R x A * word R x C)) =
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (twist R B hB (word R x A * word R x C)) := by
      simpa only [twist] using CliffordAlgebra.changeForm_contractLeft
        (negative_form_zero R B hB) (B (x a)) (word R x A * word R x C)
    have hd : (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a)))
        (twist R B hB (word R x A * word R x C)) =
        ∑ j : Fin C.length, ((-1 : R) ^ (A.length + (j : ℕ)) * B (x a) (x C[j])) •
          exteriorEvaluate R (fun b c => B (x b) (x c)) x (terms A (C.eraseIdx j)) := by
      rw [← hcomm, contract_word_mul_of_zero R x (B (x a)) A _ haA, contract_word]
      simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_smul, map_sum,
        Finset.smul_sum, smul_smul, pow_add, mul_assoc]
      apply Finset.sum_congr rfl
      intro j hj
      have hCC' : ∀ b ∈ C.eraseIdx j, ∀ c ∈ C.eraseIdx j, B (x b) (x c) = 0 :=
        fun b hb c hc => hCC b (List.eraseIdx_subset hb) c (List.eraseIdx_subset hc)
      rw [ih (C.eraseIdx j) hAA' hCC']
    rw [word_cons, mul_assoc, twist_ι_mul, hd, ih C hAA' hCC, exteriorEvaluate_terms_cons]

theorem exterior_matching_exchange (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms C A) := by
  rw [← twist_word_product R B hB x A C hAA hCC,
    ← twist_word_product R B hB x C A hCC hAA, word_block_exchange]
  simp only [Units.smul_def, map_zsmul]

theorem full_matching_vacuum (u v : α → OneParticle R) (A C : List α) :
    Fock.augmentation R
        (Fock.normalList R (A.map fun a => (u a, v a))
          (Fock.normalList R (C.map fun a => (u a, v a)) 1)) =
      ((terms A C).map fun t =>
        if t.remaining = [] then
          coefficient R (fun a b => Fock.coordinateDual R (v a) (u b)) t else 0).sum := by
  rw [normalList_product]
  simp only [evaluate, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [map_smul, Fock.augmentation_normalList_one, List.map_eq_nil_iff]
  by_cases h : t.remaining = [] <;> simp [h, smul_eq_mul]

end Lemmata.FockCircuits.Matching

end

-- module Lemmata.FockCircuits.MatchingResidue
section
set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]

theorem poleSelector_monomial (s c : R) (d j : ℕ) :
    poleSelector R s d (Polynomial.monomial j c) =
      if j ≤ d then s ^ (d - j) * c else 0 := by
  classical
  simp [poleSelector, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
    Finset.mem_range, smul_eq_mul]

variable {α : Type*}

theorem sourceNormalMap_word (x : α → OneParticle R × OneParticle R) (A : List α) :
    sourceNormalMap R x (word R (fun i => Finsupp.single i 1) A) =
      Fock.normalList R (A.map x) := by
  change Fock.normalSymbol R
    (ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A)) = _
  have he : ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A) =
      ((A.map x).map (ExteriorAlgebra.ι R)).prod := by
    unfold word
    simp only [map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul]
  rw [he, Fock.normalSymbol_word]

theorem baseChange_generator (i : α) :
    (sourceExteriorMap R (α := α))
        (ExteriorAlgebra.ι (Polynomial R) (extendedSource R i)) =
      (1 : Polynomial R) ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single i 1) := by
  simp [sourceExteriorMap, extendedSource]

theorem baseChange_word (A : List α) :
    (sourceExteriorMap R (α := α))
        (word (Polynomial R) (extendedSource R) A) =
      (1 : Polynomial R) ⊗ₜ[R] word R (fun i => Finsupp.single i 1) A := by
  induction A with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons a A ih =>
    rw [word_cons, map_mul, baseChange_generator, ih,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, word_cons]

theorem residueMap_smul_word (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (p : Polynomial R) (A : List α) :
    residueMap R s d x (p • word (Polynomial R) (extendedSource R) A) =
      poleSelector R s d p • Fock.normalList R (A.map x) := by
  unfold residueMap
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, map_smul, baseChange_word,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul,
    sourceNormalMap_word]
  rfl

theorem commonForm_isAlt (γ : ℕ → ℕ → R) : (commonForm R γ).IsAlt :=
  alternatingPart_isAlt (Polynomial R) _

theorem commonForm_apply (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) :
    commonForm R γ (extendedSource R i) (extendedSource R j) =
      Polynomial.monomial (crossPole i j) (crossGamma R γ i j) := by
  simp only [commonForm, alternatingPart_apply, sourceForm_apply]
  cases i <;> cases j <;>
    simp [forwardPolynomial, crossGamma, crossPole, Nat.add_comm]

theorem prod_monomials {β : Type*} (P : List β) (p : β → ℕ) (c : β → R) :
    (P.map fun x => Polynomial.monomial (p x) (c x)).prod =
      Polynomial.monomial (P.map p).sum (P.map c).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
      Polynomial.monomial_mul_monomial]

theorem coefficient_monomial (γ : α → α → R) (p : α → α → ℕ) (t : Term α) :
    coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t =
      Polynomial.monomial (t.pairs.map fun q => p q.1 q.2).sum (coefficient R γ t) := by
  have hs : (t.sign : Polynomial R) = Polynomial.C (t.sign : R) := by simp
  unfold coefficient
  rw [hs, prod_monomials, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, zero_add]

theorem selected_coefficient (s : R) (d : ℕ) (γ : α → α → R)
    (p : α → α → ℕ) (t : Term α) :
    poleSelector R s d
        (coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t) =
      if (t.pairs.map fun q => p q.1 q.2).sum ≤ d then
        s ^ (d - (t.pairs.map fun q => p q.1 q.2).sum) * coefficient R γ t else 0 := by
  rw [coefficient_monomial, poleSelector_monomial]

theorem residueMap_exteriorEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (κ : α → α → Polynomial R)
    (T : List (Term α)) :
    residueMap R s d x (exteriorEvaluate (Polynomial R) κ (extendedSource R) T) =
      (T.map fun t => poleSelector R s d (coefficient (Polynomial R) κ t) •
        Fock.normalList R (t.remaining.map x)).sum := by
  simp only [exteriorEvaluate, map_list_sum, List.map_map, Function.comp_def,
    residueMap_smul_word]

theorem residueMap_selectedEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (γ : α → α → R) (p : α → α → ℕ)
    (T : List (Term α)) :
    residueMap R s d x
        (exteriorEvaluate (Polynomial R)
          (fun i j => Polynomial.monomial (p i j) (γ i j)) (extendedSource R) T) =
      selectedEvaluate R s d γ p x T := by
  rw [residueMap_exteriorEvaluate]
  simp only [selectedEvaluate, selected_coefficient]

theorem selected_matching_exchange (s : R) (d : ℕ) (γ : ℕ → ℕ → R)
    (x : (ℕ ⊕ ℕ) → OneParticle R × OneParticle R) (A C : List ℕ) :
    selectedEvaluate R s d (crossGamma R γ) crossPole x
        (terms (A.map Sum.inl) (C.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        selectedEvaluate R s d (crossGamma R γ) crossPole x
          (terms (C.map Sum.inr) (A.map Sum.inl)) := by
  have hAA : ∀ a ∈ A.map Sum.inl, ∀ b ∈ A.map Sum.inl,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have hCC : ∀ a ∈ C.map Sum.inr, ∀ b ∈ C.map Sum.inr,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have he := exterior_matching_exchange (Polynomial R) (commonForm R γ)
    (commonForm_isAlt R γ) (extendedSource R) (A.map Sum.inl) (C.map Sum.inr) hAA hCC
  have h := congrArg (residueMap R s d x) he
  simpa only [commonForm_apply, residueMap_selectedEvaluate, List.length_map,
    Units.smul_def, map_zsmul] using h

end Lemmata.FockCircuits.Matching

end

-- module Lemmata.FockCircuits.SignedKernel
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem orientPair_pole (p : SourceIndex × SourceIndex) :
    (orientPair p).1 + (orientPair p).2 + 1 = derivative p.1 + derivative p.2 + 1 := by
  rcases p with ⟨i, j⟩
  cases i <;> cases j <;> simp [orientPair, derivative, Nat.add_comm]

theorem orientPair_left (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).1 + 1 = leftSourceWeight p.1 + leftSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, leftSourceWeight]

theorem orientPair_right (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).2 + 1 = rightSourceWeight p.1 + rightSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, rightSourceWeight]

theorem orientedPairs_pole (t : Matching.Term SourceIndex) :
    poleSum (orientedPairs t) = Matching.pole derivative t := by
  simp only [poleSum, orientedPairs, Matching.pole, List.map_map, Function.comp_def,
    orientPair_pole]

theorem orientedPairs_left (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedLeftWeight (orientedPairs t) =
      (t.pairs.map fun p => leftSourceWeight p.1 + leftSourceWeight p.2).sum := by
  simp only [pairedLeftWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_left p (ht p hp)

theorem orientedPairs_right (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedRightWeight (orientedPairs t) =
      (t.pairs.map fun p => rightSourceWeight p.1 + rightSourceWeight p.2).sum := by
  simp only [pairedRightWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_right p (ht p hp)

theorem forward_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, he⟩ := List.mem_map.mp hs.1
  obtain ⟨n, hn, hf⟩ := List.mem_map.mp hs.2
  left
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem reverse_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, he⟩ := List.mem_map.mp hs.1
  obtain ⟨m, hm, hf⟩ := List.mem_map.mp hs.2
  right
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem forward_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem forward_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem reverse_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem reverse_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem sourceWeight_sum (A : List SourceIndex) :
    (A.map sourceWeight).sum = ((A.map leftSourceWeight).sum : ℤ) := by
  induction A with
  | nil => simp
  | cons i A ih =>
    cases i <;> simp [sourceWeight, leftSourceWeight, ih, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one]

theorem forward_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := forward_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem reverse_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := reverse_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem sourceEnergy_mod_two (A : List ℕ) : sourceEnergy A % 2 = A.length % 2 := by
  induction A with
  | nil => simp
  | cons m A ih =>
    rw [sourceEnergy_cons, List.length_cons]
    omega

theorem weight_derivative_left (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inl) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem weight_derivative_right (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inr) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem forward_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((A.map (Sum.inl : ℕ → SourceIndex)).length +
      (B.map (Sum.inr : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_left, weight_derivative_right, ← orientedPairs_pole] at h
  omega

theorem reverse_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((B.map (Sum.inr : ℕ → SourceIndex)).length +
      (A.map (Sum.inl : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_right, weight_derivative_left, ← orientedPairs_pole] at h
  omega

theorem forward_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_left, weight_derivative_right,
    ← orientedPairs_pole] at h
  omega

theorem reverse_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_right, weight_derivative_left,
    ← orientedPairs_pole] at h
  omega

variable (R : Type*) [CommRing R]

theorem forward_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [forward_unmatched_weight ht, ← hIJ] at h
  exact h

theorem reverse_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [reverse_unmatched_weight ht, ← hIJ] at h
  exact h

theorem coordinateDual_leftVectors (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (TwoColour.leftVector R L a) (TwoColour.leftVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (2 * (i : ℕ)) (1 : R))
    (TwoColour.leftVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← leftParticle_finiteVector, leftParticle_even, finiteVector_apply]

theorem normalSource_forward (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inl m)).2
        (normalSource R L (Sum.inr n)).1 = forwardTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, scaledNegative R m k *
      LaurentPolynomial.C (positiveCoefficient n k : R)) = forwardTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => scaledNegative R m k * LaurentPolynomial.C (positiveCoefficient n k : R)) L]
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledNegative, forwardMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_reverse (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inr n)).2
        (normalSource R L (Sum.inl m)).1 = reverseTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, LaurentPolynomial.C (negativeCoefficient n k : R) *
      scaledPositive R m k) = reverseTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => LaurentPolynomial.C (negativeCoefficient n k : R) * scaledPositive R m k) L]
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledPositive, reverseMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_list (L : ℕ) (A : List SourceIndex) :
    A.map (normalSource R L) =
      TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) := by
  simp only [TwoColour.colouredList, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  rfl

theorem forward_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_forward R L m n

theorem reverse_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_reverse R L m n

theorem forward_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map (pairConstant R)).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (forward_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).1

theorem reverse_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (reverse_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).2

theorem matrix_single_vacuum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      Fock.augmentation R
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R B.val)) := by
  rw [matrix_single_eq_normalList, one_mul, Fock.augmentation_eq_basis_empty]

theorem constantTerm_C_mul (c : R) (p : LaurentPolynomial R) :
    (LaurentPolynomial.C c * p).coeff 0 = c * p.coeff 0 := by
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add]

theorem normalCoefficient_nil (L : ℕ) (I J : Finset ℕ) :
    normalCoefficient R L [] I J =
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) := by
  simp only [normalCoefficient, List.map_nil, TwoColour.colouredList,
    Fock.normalList_nil, LinearMap.id_coe, id_eq, kernel_diagonal_coefficient]
  by_cases hIJ : I = J
  · subst J
    by_cases hI : I ⊆ Finset.range L <;> simp [hI]
  · simp [hIJ]

theorem full_forward_term_zero (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hempty : t.remaining = [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) (I J : Finset ℕ) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 = 0 := by
  rw [forward_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul,
    full_forward_constantTerm R L (orientedPairs t) d (forward_full_pole ht hempty d hdegree),
    mul_zero]

theorem full_reverse_term_value (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hempty : t.remaining = [])
    (d : ℕ) (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((-1 : R) ^ d *
          ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod) := by
  have hleft := reverse_left_conservation ht
  have hP : ∀ p ∈ orientedPairs t, p.1 < L := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    omega
  rw [reverse_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul, full_reverse_constantTerm R L (orientedPairs t) d hP]

theorem kernelEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    kernelEntry R L I J (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) =
      normalCoefficient R L A I J := by
  change (colourBasis (LaurentPolynomial R)).repr
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J) = _
  rw [normalSource_list]
  rfl

theorem crossPole_sum (t : Matching.Term SourceIndex) :
    (t.pairs.map fun p => Matching.crossPole p.1 p.2).sum = poleSum (orientedPairs t) := by
  rw [orientedPairs_pole]
  rfl

theorem kernelEntry_selectedEvaluate (L d : ℕ) (T : List (Matching.Term SourceIndex))
    (I J : Finset ℕ) :
    kernelEntry R L I J
        (Matching.selectedEvaluate (LaurentPolynomial R)
          (LaurentPolynomial.T (R := R) 2 - 1) d
          (Matching.crossGamma (LaurentPolynomial R)
            (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R)))
          Matching.crossPole (normalSource R L) T) =
      (T.map fun t => commonTerm R L d t I J).sum := by
  simp only [Matching.selectedEvaluate, map_list_sum, List.map_map, Function.comp_def,
    map_smul, kernelEntry_normalList, crossPole_sum, commonTerm, smul_eq_mul]

theorem common_sum_exchange (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum := by
  have h := Matching.selected_matching_exchange (LaurentPolynomial R)
    (LaurentPolynomial.T (R := R) 2 - 1) d
    (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))
    (normalSource R L) A B
  have he := congrArg (kernelEntry R L I J) h
  simpa only [Units.smul_def, map_zsmul, kernelEntry_selectedEvaluate] using he

theorem forward_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) * ((orientedPairs t).map (pairConstant R)).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, derivative, pairConstant]

theorem reverse_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, pairConstant]

theorem constantTerm_weighted_C (c : R) (s p v : LaurentPolynomial R) :
    (s * (LaurentPolynomial.C c * p) * v).coeff 0 = c * (s * p * v).coeff 0 := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, constantTerm_C_mul]

theorem forward_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 = (commonTerm R L d t I J).coeff 0 := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := forward_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_forward_term_zero R L ht hempty d hdegree I J]
    simp only [commonTerm, hnot, ite_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  · have hp := forward_partial_pole ht hempty d hdegree
    rw [actualTerm, forward_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, if_pos hp,
      forward_common_coefficient R ht, constantTerm_weighted_C]
    rw [forward_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

theorem reverse_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 =
      (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_reverse_term_value R L ht hempty d hw I J hcut]
    simp only [commonTerm, hnot, ite_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, reverseScalar, hempty, ite_true, zero_add]
  · have hp := reverse_partial_pole ht hempty d hdegree
    rw [actualTerm, reverse_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, if_pos hp,
      reverse_common_coefficient R ht, constantTerm_weighted_C,
      reverseScalar, if_neg hempty, add_zero]
    rw [reverse_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

theorem colourEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    colourEntry R I J
        (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L)) = normalCoefficient R L A I J := by
  change kernelEntry R L I J
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) = _
  exact kernelEntry_normalList R L A I J

theorem productPolynomial_eq_sum (L d : ℕ) (A B : List SourceIndex) (I J : Finset ℕ) :
    productPolynomial R L d A B I J =
      ((Matching.terms A B).map fun t => actualTerm R L d t I J).sum := by
  let wEntry : Fock (LaurentPolynomial R) →ₗ[LaurentPolynomial R] LaurentPolynomial R :=
    (LinearMap.mulLeft (LaurentPolynomial R) ((LaurentPolynomial.T (R := R) 2 - 1) ^ d)).comp
      (colourEntry R I J)
  change wEntry
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
        (TwoColour.kernel (LaurentPolynomial R) L))) = _
  rw [Matching.normalList_product]
  unfold Matching.evaluate
  rw [map_list_sum]
  simp only [List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have heta : t.remaining.map (fun a => ((normalSource R L a).1, (normalSource R L a).2)) =
      t.remaining.map (normalSource R L) := by
    apply List.map_congr_left
    intro a ha
    cases a <;> rfl
  rw [heta]
  simp only [wEntry, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    colourEntry_normalList, smul_eq_mul, actualTerm]
  ring

theorem constantTerm_list_sum (P : List (LaurentPolynomial R)) :
    P.sum.coeff 0 = (P.map fun p => p.coeff 0).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih, List.map_cons]

theorem forward_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 =
      (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact forward_term_constantTerm R L ht d hdegree hw I J hIJ hcut

theorem reverse_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 +
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  have he : ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
      fun t => (actualTerm R L d t I J).coeff 0).sum =
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    exact reverse_term_constantTerm R L ht d hdegree hw I J hIJ hcut
  rw [he, List.sum_map_add]

theorem product_residue (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      - (((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => reverseScalar R L d t I J).sum) := by
  have hc : (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum).coeff 0 =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum).coeff 0 := by
    simpa only [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff 0) (common_sum_exchange R L d A B I J)
  rw [forward_product_constantTerm R L A B d hdegree hw I J hIJ hcut,
    reverse_product_constantTerm R L A B d hdegree hw I J hIJ hcut, hc, smul_add]
  abel

theorem augmentationEntry_normalList (A : List (OneParticle R × OneParticle R)) :
    augmentationEntry R (Fock.normalList R A) = if A = [] then 1 else 0 :=
  Fock.augmentation_normalList_one R A

theorem augmentationEntry_selected (D : ℕ) (γ : SourceIndex → SourceIndex → R)
    (x : SourceIndex → OneParticle R × OneParticle R) (T : List (Matching.Term SourceIndex))
    (hfull : ∀ t ∈ T, t.remaining = [] → poleSum (orientedPairs t) = D) :
    augmentationEntry R (Matching.selectedEvaluate R 0 D γ Matching.crossPole x T) =
      fullMatchingSum R γ T := by
  simp only [Matching.selectedEvaluate, fullMatchingSum, map_list_sum,
    List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [augmentationEntry_normalList]
  simp only [List.map_eq_nil_iff]
  by_cases he : t.remaining = []
  · have hp := hfull t ht he
    simp [crossPole_sum, hp, he, smul_eq_mul]
  · simp [he, smul_eq_mul]

theorem fullMatchingSum_exchange (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) := by
  let x : SourceIndex → OneParticle R × OneParticle R := fun _ => (0, 0)
  have h := Matching.selected_matching_exchange R 0 (d + 1)
    (fun m n => (Fock.contractionCoefficient m n : R)) x A B
  have he := congrArg (augmentationEntry R) h
  rw [Units.smul_def, map_zsmul,
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => forward_full_pole ht hempty d hdegree),
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => reverse_full_pole ht hempty d hdegree)] at he
  simpa only [Units.smul_def] using he

theorem finiteVector_single (L : ℕ) (i : Fin L) :
    finiteVector R L (Pi.single i (1 : R)) = Finsupp.single (i : ℕ) 1 := by
  classical
  simp [finiteVector, Pi.single_apply]

theorem vacuumSource_forward (L m n : ℕ) (hn : n < L) :
    Fock.coordinateDual R (vacuumSource R L (Sum.inl m)).2
        (vacuumSource R L (Sum.inr n)).1 = (Fock.contractionCoefficient m n : R) := by
  change Fock.coordinateDual R (finiteVector R L (fun k => (negativeCoefficient m k : R)))
    (Finsupp.single n 1) = _
  rw [← finiteVector_single R L ⟨n, hn⟩, coordinateDual_finiteVector]
  simp [Pi.single_apply, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]

theorem vacuumSource_left_list (L : ℕ) (A : Index L) :
    ((A.val.sort.map Sum.inl).map (vacuumSource R L)) = plainList R L (sourceWord R L A) := by
  simp only [plainList, sourceWord, List.map_map, Function.comp_def, vacuumSource]

theorem vacuumSource_right_vacuum (L : ℕ) (B : Index L) :
    Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1 = Fock.basis R B.val := by
  rw [Fock.normalList_one, Fock.basis_eq_sorted_prod]
  simp only [List.map_map, Function.comp_def, vacuumSource]
  rfl

theorem vacuum_matching_coefficient (L : ℕ) (A B : Index L) {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) :
    Matching.coefficient R
        (fun i j => Fock.coordinateDual R (vacuumSource R L i).2 (vacuumSource R L j).1) t =
      Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t := by
  unfold Matching.coefficient
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hnB : n ∈ B.val := by simpa only [Finset.mem_sort] using hn
  have hnL : n < L := Finset.mem_range.mp (Finset.mem_powerset.mp B.property hnB)
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [vacuumSource_forward R L m n hnL, Matching.crossGamma]

theorem matrix_single_vacuum_eq_fullMatchingSum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      fullMatchingSum R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) := by
  rw [matrix_single_vacuum, ← vacuumSource_left_list, ← vacuumSource_right_vacuum]
  have h := Matching.full_matching_vacuum R
    (fun i => (vacuumSource R L i).1) (fun i => (vacuumSource R L i).2)
    (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
  change Fock.augmentation R
    (Fock.normalList R ((A.val.sort.map Sum.inl).map (vacuumSource R L))
      (Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1)) = _
  rw [h]
  unfold fullMatchingSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [vacuum_matching_coefficient R L A B ht]

theorem reverse_gamma_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t =
      (t.sign : R) *
        ((orientedPairs t).map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  unfold Matching.coefficient
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [Matching.crossGamma, Function.comp_def, orientPair]

theorem neg_contraction_product (P : List (ℕ × ℕ)) :
    (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod * (-1 : R) ^ poleSum P := by
  have hn : (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
    simpa only [List.map_map, Function.comp_def, List.length_map] using
      List.prod_map_neg (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R))
  rw [hn]
  exact (contraction_product_reversal R P).symm

theorem reverse_fullMatchingSum (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) =
      (-1 : R) ^ (d + 1) * reverseFullSum R A B := by
  unfold fullMatchingSum reverseFullSum
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    rw [if_pos hempty, if_pos hempty, reverse_gamma_coefficient R ht,
      neg_contraction_product, hp]
    ring
  · simp only [hempty, ite_false, mul_zero]

theorem reverseScalar_sum (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        ((-1 : R) ^ d * reverseFullSum R A B) := by
  unfold reverseScalar reverseFullSum
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · simp only [hempty, ite_true]
    ring
  · simp only [hempty, ite_false, mul_zero]

theorem product_residue_scalar_lists (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        fullMatchingSum R
          (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) := by
  rw [product_residue R L A B d hdegree hw I J hIJ hcut,
    reverseScalar_sum, fullMatchingSum_exchange R A B d hdegree,
    reverse_fullMatchingSum R A B d hdegree]
  simp only [Units.smul_def, zsmul_eq_mul]
  rw [pow_succ]
  ring

theorem product_residue_scalar (L : ℕ) (A B : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B.val.sort ≤ 2 * L) :
    (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
          (productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  rw [matrix_single_vacuum_eq_fullMatchingSum]
  generalize ha : A.val.sort = a at hdegree hw ⊢
  generalize hb : B.val.sort = b at hdegree hw hcut ⊢
  exact product_residue_scalar_lists R L a b d hdegree hw I J hIJ hcut

theorem normalMatrix_mul {L : ℕ} (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (normalMatrix R L S * normalMatrix R L T) I J =
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L S)
          (Fock.normalList R (plainList R L T) (Fock.basis R J.val))) I.val := by
  classical
  rw [Matrix.mul_apply]
  simp only [normalMatrix]
  have hcomp := KernelRectangle.coefficientMatrix_comp_projection (Fock.basis R)
    (fun I : Index L => I.val) (Fock.normalList R (plainList R L T))
    (Fock.normalList R (plainList R L S)) I J
  have hfixed := finiteProjection_normalList R T (Fock.basis R J.val)
    (finiteProjection_basis R J.val (Finset.mem_powerset.mp J.property))
  change (Fock.basis R).repr (Fock.normalList R (plainList R L S)
    (finiteProjection R L (Fock.normalList R (plainList R L T) (Fock.basis R J.val)))) I.val = _ at hcomp
  rw [hfixed] at hcomp
  rw [hcomp]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

theorem kernel_normalMatrix {L : ℕ} (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) = normalMatrix R L S I J := by
  rw [normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  change (dualSign J.val : R) * ((dualSign J.val : R) * _) = _
  rw [← mul_assoc, hs, one_mul]
  rfl

theorem normalLists_kernel_coefficient {L : ℕ}
    (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.normalList R (TwoColour.colouredList R L T) (TwoColour.kernel R L)))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) * (normalMatrix R L S * normalMatrix R L T) I J := by
  rw [normalList_kernel_coevaluation, normalMatrix_mul]
  simp only [map_sum, map_smul, normalList_leftInclusion_mul_right,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    leftInclusion_right_coefficient]
  simp

theorem normalMatrix_scaled {L : ℕ} (A I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((A.val.sort.map Sum.inl).map (sourceCoefficients R L)) I J =
      scaledMatrix R L A I J := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simp only [List.map_map, Function.comp_def, sourceSymbol, scaledMatrix]

theorem normalMatrix_unscaled {L : ℕ} (B I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((B.val.sort.map Sum.inr).map (sourceCoefficients R L)) I J =
      LaurentPolynomial.C (matrix R L (Pi.single B 1) I J) := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simpa only [List.map_map, Function.comp_def, sourceSymbol] using
    unscaledMatrix_eq_constant R L B I J

theorem sourceEnergy_sort (I : Finset ℕ) : sourceEnergy I.sort = doubledEnergy I := by
  simpa only [sourceEnergy, Matching.weight, doubledEnergy, id_eq, Finset.sort_toFinset] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

theorem productPolynomial_normalMatrix (L d : ℕ) (A B : List SourceIndex) (I J : Index L) :
    productPolynomial R L d A B I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (normalMatrix (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) *
            normalMatrix (LaurentPolynomial R) L (B.map (sourceCoefficients R L))) I J) := by
  change (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
        (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L))) (colourIndex I.val J.val) = _
  rw [normalSource_list, normalSource_list, normalLists_kernel_coefficient]
  ring

theorem forward_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (scaledMatrix R L A * constantMatrix R L B) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem reverse_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem kernel_coefficient_identity {L : ℕ} (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val) =
      if I = J then 1 else 0 := by
  have h := kernel_normalMatrix R (L := L) [] I J
  simp only [TwoColour.colouredList, List.map_nil, Fock.normalList_nil,
    LinearMap.id_apply, normalMatrix, plainList, Module.Basis.repr_self_apply] at h
  have he : J.val = I.val ↔ I = J := by
    constructor
    · intro h
      exact Subtype.ext h.symm
    · intro h
      subst J
      rfl
  simpa only [he] using h

theorem weighted_matrix_residue (L : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val)
    (hcut : doubledEnergy I.val + sourceEnergy B.val.sort ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0 -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0 =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0
  let ε : R := (dualSign J.val : R)
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  let k : R := (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val)
  let l : R := matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B
  have h := product_residue_scalar R L A B d hdegree hw I.val J.val hIJ hcut
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) := by simp
  rw [hC, constantTerm_C_mul, constantTerm_C_mul] at h
  change ε * a - u • (ε * b) = k * l at h
  have he := congrArg (fun z : R => ε * z) h
  have hs : ε * ε = 1 := by
    simpa only [ε, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  have hk : ε * k = if I = J then 1 else 0 := kernel_coefficient_identity R I J
  change a - u • b = (if I = J then (1 : R) else 0) * l
  simp only [Units.smul_def, zsmul_eq_mul] at he ⊢
  have hleft : ε * (ε * a - (((u : ℤ) : R) * (ε * b))) =
      (ε * ε) * (a - ((u : ℤ) : R) * b) := by ring
  have hright : ε * (k * l) = (ε * k) * l := by ring
  rw [hleft, hs, one_mul, hright, hk] at he
  exact he

end Lemmata.FockCircuits.FiniteIdentity

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- The initial cube dimension and selector tolerance can be fixed before choosing
the host geometry or the processor length. -/
theorem exists_cube_dimension :
    ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧
      100 * (2 * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) + η) < 1 / 10 ^ 6 := by
  refine ⟨64, 1 / 10 ^ 10, by norm_num, ?_⟩
  have hpow : ((2 : ℝ) ^ (64 : ℕ)) ^ (-1 / 2 : ℝ) = ((2 : ℝ) ^ (32 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  rw [hpow]
  norm_num

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireTensor
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

attribute [instance] Tensor.finiteBasis

variable {k : Type u} {J : Type v}

section Restrictions

variable [Fintype J] [CommSemiring k]

end Restrictions

section Products

variable [Fintype J] [CommSemiring k]

end Products

section DirectSum
variable [Fintype J] [CommSemiring k]

/-- Merging corresponding coordinates of the two blocks realizes the
ordinary sum as a restriction of the direct sum. -/
theorem directSum_restricts_add {B : J → Type w} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    Restricts (directSum (Tensor.mk B b T) (Tensor.mk B b U)) (Tensor.mk B b (T + U)) := by
  classical
  let L (j : J) (c : B j) (p : B j ⊕ B j) : k := if c = p.elim id id then 1 else 0
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (C := B) (Tensor.mk B b T) (Tensor.mk B b U) L).trans ?_
  change applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) T +
      applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) U = T + U
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end DirectSum

section Summand
variable [Fintype J] [CommSemiring k] [Nonempty J]

end Summand

open scoped Classical in
/-- Contraction of the equality network leaves exactly one sum per edge,
including when there are parallel edges or repeated parties. -/
theorem applyLocal_wireNetwork [Fintype J] [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] {C : J → Type*}
    (L : ∀ j, C j → (wireNetwork (k := k) a b I).Basis j → k) (c : (j : J) → C j) :
    applyLocal L (wireNetwork a b I).coeff c =
      ∑ x : (e : E) → I e, ∏ j, L j (c j) (edgeAssignment a b x j) := by
  classical
  unfold applyLocal
  let f := fun z : (j : J) → (wireNetwork (k := k) a b I).Basis j ↦
    (∏ j, L j (c j) (z j)) * (wireNetwork (k := k) a b I).coeff z
  change (∑ z, f z) = _
  calc
    _ = ∑ xy, f (endpointEquiv a b I xy) := ((endpointEquiv a b I).sum_comp f).symm
    _ = _ := ?_
  dsimp only [f]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp [wireNetwork, endpointEquiv, Fintype.prod_boole, ← funext_iff, mul_ite, edgeAssignment]

end WireTensor

namespace WireTensor

variable {k : Type u} {J : Type v} [Fintype J] [Nonempty J]

end WireTensor

namespace WireTensor

section WireArithmetic

variable {k : Type u} {J : Type v}

section Wires

variable [Fintype J] [CommSemiring k]

/-- Sending each copy of the unit to the matching pair of endpoint basis
vectors produces a wire of the same dimension. -/
theorem diagonal_restricts_wire (a b : J) (I : Type*) [Fintype I] :
    Restricts (diagonal (k := k) I) (wire a b I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = b → I)) (i : I) : k :=
    if (∀ h, z.1 h = i) ∧ (∀ h, z.2 h = i) then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  simp only [applyLocal, diagonal, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single (fun _ ↦ (z a).1 rfl)]
  · have he : (∀ j, (∀ h : j = a, (z j).1 h = (z a).1 rfl) ∧
                (∀ h : j = b, (z j).2 h = (z a).1 rfl)) ↔ (z a).1 rfl = (z b).2 rfl := by
      constructor
      · exact fun h ↦ ((h b).2 rfl).symm
      · intro h j
        exact ⟨by rintro rfl; rfl, by rintro rfl; exact h.symm⟩
    have hc : ∃ i : I, ∀ _ : J, (z a).1 rfl = i := ⟨_, fun _ ↦ rfl⟩
    simp only [hc, ite_true, mul_one, he]
  · intro x _ hx
    split_ifs with hloc hdiag
    · obtain ⟨i, hi⟩ := hdiag
      exact False.elim (hx (funext (fun j ↦ (hi j).trans ((hi a).symm.trans ((hloc a).1 rfl).symm))))
    all_goals simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Wires

section UnitWires

variable [Fintype J] [CommSemiring k]

end UnitWires

end WireArithmetic

end WireTensor

universe z

namespace WireTensor

variable {k J R : Type*} [CommSemiring k] [Fintype J] [Fintype R]

private theorem prod_at [DecidableEq J] (a : J) (f : ∀ j, j = a → k) :
    ∏ j, (if h : j = a then f j h else 1) = f a rfl := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

open scoped Classical in
/-- Any matrix factorization across a cut of the terminal roles can be realized
by terminal-to-center wires plus a rank wire between the two centers. Roles and
centers may coincide as parties. Used for both shifted cuts in Lemma 3.2. -/
theorem cutFactorization_restricts (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type z) [∀ r, Fintype (B r)] (K : Type z) [Fintype K]
    (F : ((r : R) → side r = false → B r) → K → k)
    (G : ((r : R) → side r = true → B r) → K → k) :
    Restricts (wireNetwork (cutSource place center) (cutTarget side center) (cutBasis B K))
      (placedTensor place B (fun x ↦ ∑ z, F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z)) := by
  classical
  let _ : DecidableEq (Option R) := Classical.decEq _
  let a := cutSource place center
  let b := cutTarget side center
  let I := cutBasis B K
  let L (j : J) (u : (r : R) → j = place r → B r)
      (w : (wireNetwork (k := k) a b I).Basis j) : k :=
    (∏ r, if h : j = place r then (if u r h = w.1 (some r) h then (1 : k) else 0) else 1) *
    (if h : j = center false then
      F (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.1 none h) else 1) *
    (if h : j = center true then
      G (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.2 none h) else 1)
  refine ⟨L, ?_⟩
  funext u
  refine (applyLocal_wireNetwork a b I L u).trans ?_
  let f := fun x : (e : Option R) → I e ↦ ∏ j, L j (u j) (edgeAssignment a b x j)
  change (∑ x, f x) = _
  calc
    _ = ∑ p, f (cutBasisEquiv B K p) := ((cutBasisEquiv B K).sum_comp f).symm
    _ = _ := ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  let out := fun r ↦ u (place r) r rfl
  have hp (x : (r : R) → B r) : f (cutBasisEquiv B K (z, x)) =
      (if out = x then 1 else 0) * F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z := by
    dsimp only [f, L, edgeAssignment, cutBasisEquiv, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
    simp_rw [prod_at]
    simp [Fintype.prod_boole, out, ← funext_iff]
  change (∑ x, f (cutBasisEquiv B K (z, x))) = _
  simp_rw [hp]
  simp [ite_mul, out]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireSpectrum
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor

section Diagonals

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

end Diagonals

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Ordinary addition of arrays in common bases is subadditive at a spectral point. -/
theorem value_add_le {B : J → Type} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    F.value (.mk B b (T + U)) ≤ F.value (.mk B b T) + F.value (.mk B b U) :=
  (F.monotone (directSum_restricts_add T U)).trans_eq (F.value_directSum _ _)

end SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

namespace SpectralPoint

variable (F : SpectralPoint k J)

private theorem value_finProduct (n : ℕ) (T : Fin n → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ i, F.value (T i) := by
  classical
  induction n with
  | zero =>
    have h : Restricts unit (tensorFamilyProduct T) ∧ Restricts (tensorFamilyProduct T) unit := by
      apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((i : Fin 0) → (T i).Basis j))
      intro c
      simp [tensorFamilyProduct, unit]
    simpa using (F.value_eq_of_mutual h).symm.trans F.value_unit
  | succ n ih =>
    let rest := tensorFamilyProduct (fun i : Fin n ↦ T i.succ)
    have h : Restricts (tensorProduct (T 0) rest) (tensorFamilyProduct T) ∧
        Restricts (tensorFamilyProduct T) (tensorProduct (T 0) rest) := by
      apply restricts_of_reindex (fun j ↦ (Fin.consEquiv (fun i ↦ (T i).Basis j)).symm)
      intro c
      change (∏ e, (T e).coeff (fun j ↦ c j e)) = _
      rw [Fin.prod_univ_succ]
      rfl
    rw [← F.value_eq_of_mutual h, F.value_tensorProduct, Fin.prod_univ_succ]
    exact congrArg (F.value (T 0) * ·) (ih _)

/-- Finite multiplicativity, including the empty product. -/
theorem value_tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ e, F.value (T e) := by
  classical
  let e := (Fintype.equivFin E).symm
  let Ts (i : Fin (Fintype.card E)) := T (e i)
  have h : Restricts (tensorFamilyProduct Ts) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (tensorFamilyProduct Ts) := by
    apply restricts_of_reindex (fun j ↦ (Equiv.piCongrLeft (fun i ↦ (T i).Basis j) e).symm)
    intro c
    change (∏ i, (T i).coeff (fun j ↦ c j i)) = _
    rw [← e.prod_comp (fun i ↦ (T i).coeff (fun j ↦ c j i))]
    rfl
  rw [← F.value_eq_of_mutual h, value_finProduct]
  exact e.prod_comp (fun i ↦ F.value (T i))

/-- The value of an equality-wire network is the product of the values of its individual
edges, even if endpoints repeat or different wires have different index types. -/
theorem value_wireNetwork {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] : F.value (wireNetwork a b I) =
      ∏ e, F.value (wire (a e) (b e) (I e)) := by
  classical
  let T (e : E) : Tensor k J := wire (a e) (b e) (I e)
  have h : Restricts (wireNetwork a b I) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (wireNetwork a b I) := by
    apply restricts_of_reindex (fun j ↦ Equiv.arrowProdEquivProdArrow E
      (fun e ↦ j = a e → I e) (fun e ↦ j = b e → I e))
    intro c
    rfl
  exact (F.value_eq_of_mutual h).trans (F.value_tensorFamilyProduct T)

end SpectralPoint

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- The spectral value of a matrix factorization is bounded by the product of the
wire values between terminals and centers and the wire between centers. -/
theorem value_cutFactorization_le {R : Type} [Fintype R]
    (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type) [∀ r, Fintype (B r)] (K : Type) [Fintype K]
    (L : ((r : R) → side r = false → B r) → K → k)
    (M : ((r : R) → side r = true → B r) → K → k) :
    F.value (placedTensor place B (fun x ↦ ∑ z, L (fun r _ ↦ x r) z * M (fun r _ ↦ x r) z)) ≤
      F.value (wire (center false) (center true) K) *
        ∏ r, F.value (wire (place r) (center (side r)) (B r)) := by
  have h := F.monotone (cutFactorization_restricts place side center B K L M)
  rw [F.value_wireNetwork, Fintype.prod_option] at h
  exact h

/-- Each edge contributes its index cardinality raised to the distance between
its endpoints. This includes parallel edges and loops. -/
theorem value_wireNetwork_eq_prod_rpow {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] (hI : ∀ e, 0 < Fintype.card (I e)) :
    (F.value (wireNetwork a b I) : ℝ) =
      ∏ e, (Fintype.card (I e) : ℝ) ^ F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork, NNReal.coe_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [F.value_wire_equiv _ _ (Fintype.equivFin (I e))]
  exact F.value_wire_eq_rpow _ _ (hI e)

/-- The value of binary wires with varying bit widths, as used in Section 6. -/
theorem value_binary_wireNetwork {E : Type} [Fintype E] (a b : E → J) (width : E → ℕ) :
    (F.value (wireNetwork a b (fun e ↦ Fin (2 ^ width e))) : ℝ) =
      (2 : ℝ) ^ ∑ e, (width e : ℝ) * F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork_eq_prod_rpow _ _ _ (fun e ↦ by simp)]
  rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- The base-two logarithm of a binary wire network's spectral value is the
sum of edge widths weighted by wire distances. -/
theorem log2_value_binary_wireNetwork {E : Type} [Fintype E] (a b : E → J) (width : E → ℕ) :
    Real.log (F.value (wireNetwork a b (fun e ↦ Fin (2 ^ width e)))) / Real.log 2 =
      ∑ e, (width e : ℝ) * F.wireDistance (a e) (b e) := by
  rw [F.value_binary_wireNetwork, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedTensor
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w r

variable {k : Type u} {J : Type v} {R : Type r}

/-- Identity matrix on the background and new marked indices, and a local
pairing between the old marked index of the tensor and that of an operator. -/
theorem contract_marked_operator [Fintype J] [Fintype R] [CommSemiring k]
    (B : J → Type*) [∀ j, Fintype (B j)] (I : R → Type w) [∀ r, Fintype (I r)]
    (K : Type w) [Fintype K] (a : J) (place : R → J)
    (T : ((j : J) → B j) → K → k) (A : ((r : R) → I r) → K → k) :
    Restricts (tensorProduct (marked B K a T)
      (placedTensor (fun e ↦ e.elim a place) (cutBasis I K) (fun z ↦ A (fun r ↦ z (some r)) (z none))))
      (placedWith B I place (fun b y ↦ ∑ i, T b i * A y i)) := by
  classical
  let L (j : J) (out : B j × ((r : R) → j = place r → I r))
      (p : (B j × (j = a → K)) × ((e : Option R) → j = e.elim a place → cutBasis I K e)) : k :=
    if out.1 = p.1.1 ∧ (∀ r (h : j = place r), out.2 r h = p.2 (some r) h) ∧
      (∀ h : j = a, p.1.2 h = p.2 none h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let e₁ := markedEquiv B K a
  let e₂ := placedEquiv (cutBasis I K) (fun e ↦ e.elim a place)
  let e₃ : (K × ((r : R) → I r)) ≃ ((e : Option R) → cutBasis I K e) :=
    { toFun := fun xy e ↦ match e with | none => xy.1 | some r => xy.2 r
      invFun := fun x ↦ (x none, fun r ↦ x (some r))
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by funext e; cases e <;> rfl }
  let Y := tensorProduct (marked B K a T)
    (placedTensor (fun e ↦ e.elim a place) (cutBasis I K)
      (fun z ↦ A (fun r ↦ z (some r)) (z none)))
  let ei : ((((j : J) → B j) × K) × (K × ((r : R) → I r))) ≃ ((j : J) → Y.Basis j) :=
    (e₁.prodCongr (e₃.trans e₂)).trans (Equiv.arrowProdEquivProdArrow J _ _).symm
  let f (x : (j : J) → Y.Basis j) := (∏ j, L j (out j) (x j)) * Y.coeff x
  calc
    _ = ∑ x : (j : J) → Y.Basis j, f x := rfl
    _ = ∑ xy, f (ei xy) := (ei.sum_comp f).symm
    _ = _ := ?_
  let bg := fun j ↦ (out j).1
  let vals := fun r ↦ (out (place r)).2 r rfl
  have hh (b : (j : J) → B j) (k₁ k₂ : K) (y : (r : R) → I r) :
      f (ei ((b,k₁),(k₂,y))) =
        (if bg = b ∧ vals = y ∧ k₁ = k₂ then 1 else 0) * (T b k₁ * A y k₂) := by
    dsimp only [f, Y, tensorProduct, marked, placedTensor, L, ei, e₁, e₂, e₃, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.arrowProdEquivProdArrow, Equiv.symm, Equiv.coe_fn_mk, markedEquiv, placedEquiv]
    rw [Fintype.prod_boole]
    congr 2
    apply propext
    change (∀ j, (out j).1 = b j ∧ (∀ r (h : j = place r), (out j).2 r h = y r) ∧
      (∀ _h : j = a, k₁ = k₂)) ↔ _
    constructor
    · intro h
      exact ⟨funext (fun j ↦ (h j).1), funext (fun r ↦ (h (place r)).2.1 r rfl), (h a).2.2 rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩ j
      refine ⟨rfl, ?_, fun _ ↦ rfl⟩
      intro r h
      subst j
      rfl
  simp_rw [Fintype.sum_prod_type]
  simp_rw [hh]
  simp [ite_mul, ite_and, bg, vals, placedWith]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedSplitIdentity
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe w

variable {J k : Type*}

open scoped Classical in
/-- Grouping the three indices of the marked tensor and the wire gives the
coefficient of the marked tensor times the row-column Kronecker delta. -/
theorem marked_wire_mutual [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) :
    let X := tensorProduct (marked B I x T) (wire a b H)
    let Y := threeMarked B I H x a b
      (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
    Restricts X Y ∧ Restricts Y X := by
  let e (j : J) : (B j × ((r : Option Bool) → j = triplePlace x a b r → tripleBasis I H r)) ≃
      (B j × (j = x → I)) × ((j = a → H) × (j = b → H)) :=
    { toFun z := ((z.1, z.2 none), z.2 (some false), z.2 (some true))
      invFun p := (p.1.1, fun r ↦ match r with
        | none => p.1.2
        | some false => p.2.1
        | some true => p.2.2)
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

open scoped Classical in
/-- The two contracted arrays dominate the product of the marked tensor and
its identity wire under direct sum. -/
theorem marked_split_restricts [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    Restricts (directSum (splitMarkedTerm B I H x a b T P) (splitMarkedTerm B I H x a b T M))
      (tensorProduct (marked B I x T) (wire a b H)) := by
  let L := splitMarkedTerm B I H x a b T P
  let R := splitMarkedTerm B I H x a b T M
  let Y := threeMarked B I H x a b (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
  let LC : Array k L.Basis := L.coeff
  let RC : Array k L.Basis := R.coeff
  let YC : Array k L.Basis := Y.coeff
  have hsum : LC + RC = YC := by
    funext z
    let bg := fun j ↦ (z j).1
    let i : I := (z x).2 none rfl
    let α : H := (z a).2 (some false) rfl
    let β : H := (z b).2 (some true) rfl
    change (∑ j, T bg j * P i j β α) + (∑ j, T bg j * M i j β α) =
      T bg i * (if α = β then 1 else 0)
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, h]
    by_cases he : β = α <;> simp [he, eq_comm (a := α) (b := β)]
  refine (directSum_restricts_add LC RC).trans ?_
  rw [hsum]
  exact (marked_wire_mutual B I H x a b T).2

open scoped Classical in
/-- Applying the spectral point gives the subadditivity step of the relocation inequality. -/
theorem value_marked_wire_le_split [Field k] [Fintype J] (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H : Type) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    F.value (marked B I x T) * F.value (wire a b H) ≤
      F.value (splitMarkedTerm B I H x a b T P) + F.value (splitMarkedTerm B I H x a b T M) := by
  rw [← F.value_tensorProduct, ← F.value_directSum]
  exact F.monotone (marked_split_restricts B I H x a b T P M h)

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedSplitBound
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

variable {k J : Type*} [Field k] [Fintype J]

private theorem value_wire_card (F : SpectralPoint k J) (a b : J)
    (I : Type) [Fintype I] [Nonempty I] :
    (F.value (wire a b I) : ℝ) = (Fintype.card I : ℝ) ^ F.wireDistance a b := by
  rw [F.value_wire_equiv a b (Fintype.equivFin I)]
  exact F.value_wire_eq_rpow a b Fintype.card_pos

private theorem value_splitMarkedTerm_le_factor (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H K : Type) [Fintype I] [Fintype H] [Fintype K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (side : Option (Option Bool) → Bool) (center : Bool → J)
    (L : ((r : Option (Option Bool)) → side r = false → cutBasis (tripleBasis I H) I r) → K → k)
    (D : ((r : Option (Option Bool)) → side r = true → cutBasis (tripleBasis I H) I r) → K → k)
    (h : ∀ t : (r : Option (Option Bool)) → cutBasis (tripleBasis I H) I r,
      M (t (some none)) (t none) (t (some (some true))) (t (some (some false))) =
        ∑ z, L (fun r _ ↦ t r) z * D (fun r _ ↦ t r) z) :
    F.value (splitMarkedTerm B I H x a b T M) ≤
      F.value (marked B I old T) * (F.value (wire (center false) (center true) K) *
        ∏ r : Option (Option Bool), F.value (wire (r.elim old (triplePlace x a b))
          (center (side r)) (cutBasis (tripleBasis I H) I r))) := by
  let A (t : (r : Option Bool) → tripleBasis I H r) (j : I) :=
    M (t none) j (t (some true)) (t (some false))
  let op := placedTensor (fun r ↦ r.elim old (triplePlace x a b)) (cutBasis (tripleBasis I H) I)
    (fun t ↦ A (fun r ↦ t (some r)) (t none))
  have he : F.value (splitMarkedTerm B I H x a b T M) ≤ F.value (marked B I old T) * F.value op := by
    rw [← F.value_tensorProduct]
    exact F.monotone (contract_marked_operator B (tripleBasis I H) I old (triplePlace x a b) T A)
  refine he.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hh := F.value_cutFactorization_le (fun r ↦ r.elim old (triplePlace x a b)) side center
    (cutBasis (tripleBasis I H) I) K L D
  convert hh using 2
  apply congrArg _
  funext t
  exact h _

/-- The old index pairs with the row, and the new index pairs with the column. -/
theorem value_splitMarkedTerm_le_plus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L i α z * D j β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance x old * (Fintype.card H : ℝ) ^ F.wireDistance a x *
        (Fintype.card H : ℝ) ^ F.wireDistance b old) := by
  let center := fun s : Bool ↦ if s then old else x
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide false) center
    (fun t ↦ L (t (some none) rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t none rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire x old K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b old H) * F.value (wire a x H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

/-- The old index pairs with the column, and the new index pairs with the row. -/
theorem value_splitMarkedTerm_le_minus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L j α z * D i β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance old x * (Fintype.card H : ℝ) ^ F.wireDistance a old *
        (Fintype.card H : ℝ) ^ F.wireDistance b x) := by
  let center := fun s : Bool ↦ if s then x else old
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide true) center
    (fun t ↦ L (t none rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t (some none) rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire old x K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b x H) * F.value (wire a old H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralRealizable
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

attribute [instance] WireRealization.finiteParties WireRealization.nontrivialParties

/-- The choice of units for the distance matrix does not affect realizability. -/
theorem RealizableUpToScale.smul {k ι : Type*} [Field k] {d : ι → ι → ℝ}
    (h : RealizableUpToScale k d) {c : ℝ} (hc : 0 < c) :
    RealizableUpToScale k (fun i j => c * d i j) := by
  obtain ⟨w⟩ := h
  refine ⟨{ Parties := w.Parties, spectrum := w.spectrum, label := w.label,
            scale := c * w.scale, scale_pos := mul_pos hc w.scale_pos, distances := ?_ }⟩
  intro i j
  rw [w.distances, mul_assoc]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedReadout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

private lemma monomial_coeff_product (c a b : R) (u v t : ℤ) :
    (C c * T u * ((C a * T v) * C b)).coeff t =
      if u + v = t then c * (a * b) else 0 := by
  have h : C c * T u * ((C a * T v) * C b) = C (c * (a * b)) * T (u + v) := by
    rw [map_mul, map_mul, T_add]
    ring
  rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma binomial_laurent (d : ℕ) :
    (T (R := R) 2 - 1) ^ d =
      ∑ a : Fin (d + 1), C ((-1 : R) ^ (a : ℕ) * d.choose a) *
        T ((d - (a : ℕ) : ℕ) * (2 : ℤ)) := by
  classical
  rw [show T (R := R) 2 - 1 = -1 + T 2 by ring, add_pow]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, T_pow]
  ring

variable [Fintype ι]

/-- Read an arbitrary coefficient of the forward product, including its binomial multiplier. -/
theorem forward_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (energy i - energy j - q)) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem forward_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (-q)) i j) := by
  simpa only [hij, sub_self, zero_sub] using forward_coeff_any_energy energy h t A B d i j

/-- Read the same Laurent coefficient with the two operators in reverse order. -/
theorem reverse_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (energy i - energy j - q) * energyMode energy A q) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (C (B i k)) (C (A k j) * T _), monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem reverse_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (-q) * energyMode energy A q) i j) := by
  simpa only [hij, sub_self, zero_sub] using reverse_coeff_any_energy energy h t A B d i j

/-- The product of two modes vanishes outside its total energy shift. -/
theorem modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (r s : ℤ) (i j : ι) (hij : energy i - energy j ≠ r+s) :
    (energyMode energy A r * energyMode energy B s) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Opposite energy changes give zero on matrix entries of different energies. -/
theorem opposite_modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (q : ℤ) (i j : ι) (hij : energy i ≠ energy j) :
    (energyMode energy A q * energyMode energy B (-q)) i j = 0 :=
  modes_off_energy energy A B q (-q) i j (by omega)

/-- With doubled energies and the paper's coefficient index `s`, the first order
raises the intermediate energy by `2 * s+hB-2*a` and the second order lowers it
by the same amount. Here `ε` is the sign in the supercommutator. -/
theorem shifted_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB s : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (-2 * s - 2) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (-2 * s - 2) =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := 2 * s + hB - 2 * (a : ℕ)
         (energyMode energy A (-q) * energyMode energy B q) i j -
           ε * (energyMode energy B q * energyMode energy A (-q)) i j) := by
  rw [forward_coeff energy hA _ A B d i j hij, reverse_coeff energy hA _ A B d i j hij,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hq : -2 * s - 2 + hA - (d - (a : ℕ) : ℕ) * (2 : ℤ) =
      -(2 * s + hB - 2 * (a : ℕ)) := by omega
  simp only [hq, neg_neg]
  ring

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedFactorization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

namespace FieldTerm

end FieldTerm

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

private theorem sum_restrict {B : ℤ} (f : S → ℤ)
    (hf : ∀ x, B < energy x → f x = 0) :
    ∑ x : S, f x = ∑ x : Cutoff energy B, f x.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : S => energy x ≤ B)
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  apply hf
  simpa using hx

/-- For `[z^(-s-1) w^s]`, the first product has the intermediate bound
`E+H+2*s` in doubled energy, and the reversed product has `E+H-2*s`.
The two product-coordinate types display both exact integer factorizations. -/
theorem shiftedBlockFactorization (h h' H E s : ℤ) (m L : ℕ)
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ)
    (hX : ∀ i, ModeHomogeneous energy h (X i))
    (hY : ∀ j, ModeHomogeneous energy h' (Y j)) :
    HasShiftedFactorizations energy H E s m L X Y := by
  classical
  refine ⟨fun v i out => multiplier L v.1.val * X i (firstExponent L s v.1) out.val v.2.val,
    fun v j input => Y j (secondExponent s v.1) v.2.val input.val,
    fun v i input => -(multiplier L v.1.val * (-1 : ℤ)^(m*m)) *
      X i (firstExponent L s v.1) v.2.val input.val,
    fun v j out => Y j (secondExponent s v.1) out.val v.2.val, ?_⟩
  intro i j out input
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hf {x : S} (hx : E+H+2*s < energy x) :
      Y j (secondExponent s a) x input.val = 0 := by
    by_contra hn
    have := hY j _ _ _ hn
    have := input.property
    simp only [secondExponent] at *
    omega
  have hr {x : S} (hx : E+H-2*s < energy x) :
      X i (firstExponent L s a) x input.val = 0 := by
    by_contra hn
    have := hX i _ _ _ hn
    have := input.property
    have := a.isLt
    simp only [firstExponent] at *
    omega
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sub,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [sum_restrict energy _ (fun x hx => by rw [hf hx]; ring),
    sum_restrict energy _ (fun x hx => by rw [hr hx]; ring),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedPairing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Transposition exchanges the two index sets of every minor. -/
theorem compound_transpose (m : ℕ) (A : Matrix I J R) :
    compound m A.transpose = (compound m A).transpose := by
  ext s t
  exact Matrix.det_transpose _

variable [Fintype I] [Fintype J] [Fintype K]

private theorem compound_eq_toMatrix (m : ℕ) (A : Matrix I J R) :
    compound m A = LinearMap.toMatrix ((Pi.basisFun R J).exteriorPower m)
      ((Pi.basisFun R I).exteriorPower m) (exteriorPower.map m A.mulVecLin) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_apply]

/-- Cauchy–Binet over an arbitrary commutative ring. -/
theorem compound_mul (m : ℕ) (A : Matrix I J R) (B : Matrix J K R) :
    compound m (A * B) = compound m A * compound m B := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.mulVecLin_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R J).exteriorPower m)]

end

/-- If an integer Pascal minor is nonzero, each selected column index is at
most the corresponding selected row index. -/
theorem pascalMinor_support {m n : ℕ} (r c : Fin m → Fin n)
    (hr : StrictMono r) (hc : StrictMono c)
    (hdet : Matrix.det (Matrix.of fun i j => ((r i).val.choose (c j).val : ℤ)) ≠ 0) :
    ∀ k, c k ≤ r k := by
  classical
  intro k
  by_contra! hbad
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp only [Matrix.of_apply]
  suffices ∃ i, σ i ≤ k ∧ k ≤ i by
    obtain ⟨i, hrow, hcol⟩ := this
    have hlt : r (σ i) < c i :=
      (hr.monotone hrow).trans_lt (hbad.trans_le (hc.monotone hcol))
    have hzero : ((r (σ i)).val.choose (c i).val : ℤ) = 0 := by
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, smul_zero]
  by_contra! hall
  have maps : Set.MapsTo σ.symm (Finset.Iic k : Finset (Fin m)) (Finset.Iio k) := by
    intro j hj
    apply Finset.mem_Iio.mpr
    apply hall (σ.symm j)
    simpa using (Finset.mem_Iic.mp hj)
  have hcard := Finset.card_le_card_of_injOn σ.symm maps σ.symm.injective.injOn
  simp at hcard

/-- Every principal minor of the integer Pascal matrix has determinant one. -/
theorem pascalMinor_diagonal {m n : ℕ} (r : Fin m → Fin n) (hr : StrictMono r) :
    Matrix.det (Matrix.of fun i j => ((r i).val.choose (r j).val : ℤ)) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (r i).val < (r j).val := hr (show i < j from hij)
    simp [Nat.choose_eq_zero_of_lt hij']

open scoped BigOperators Matrix
open Set.powersetCard

/-- The Gram matrix of Pascal's triangle gives the contraction kernel. -/
theorem pascalGram (n : ℕ) (i j : Fin n) :
    (pascalMatrix n * (pascalMatrix n)ᵀ) i j = ((i.val + j.val).choose i.val : ℤ) := by
  change ∑ k : Fin n, (i.val.choose k.val : ℤ) * (j.val.choose k.val : ℤ) = _
  norm_cast
  rw [Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * j.val.choose k), add_comm i.val j.val,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ k ∈ Finset.range (i.val + 1), i.val.choose k * j.val.choose k := by
      refine (Finset.sum_subset (Finset.range_mono i.isLt) ?_).symm
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk), zero_mul]
    _ = _ := Finset.sum_congr rfl fun k hk => by
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]

/-- Doubling removes all half-integral mode energies in a fixed occupation sector. -/
theorem doubledSectorEnergy_eq {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = 2 * ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val + m := by
  simp [doubledSectorEnergy, Finset.sum_add_distrib, Finset.mul_sum]

private theorem sectorEnergy_le {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J ≤ doubledSectorEnergy I :=
  Finset.sum_le_sum fun k _ => by
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega

private theorem sectorEnergy_lt {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (hne : J ≠ I) (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J < doubledSectorEnergy I := by
  obtain ⟨k, hk⟩ : ∃ k, ofFinEmbEquiv.symm J k < ofFinEmbEquiv.symm I k := by
    by_contra! hall
    apply hne
    apply ofFinEmbEquiv.symm.injective
    ext k
    exact le_antisymm (h k) (hall k)
  apply Finset.sum_lt_sum
  · intro k _
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    change (ofFinEmbEquiv.symm J k).val < (ofFinEmbEquiv.symm I k).val at hk
    omega

private theorem pascalSupport {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : compound m (pascalMatrix n) I J ≠ 0) :
    ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k :=
  pascalMinor_support _ _ (ofFinEmbEquiv.symm I).strictMono (ofFinEmbEquiv.symm J).strictMono h

/-- No intermediate index outside the energy cutoff contributes to Cauchy–Binet. -/
theorem sectorPascal_gram (n m bound : ℕ) :
    (compound m (pascalMatrix n * (pascalMatrix n)ᵀ)).submatrix
        (fun I : EnergySector n m bound => I.val) Subtype.val =
      sectorPascal n m bound * (sectorPascal n m bound)ᵀ := by
  classical
  rw [compound_mul, compound_transpose]
  ext I J
  simp only [sectorPascal, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  let good := fun K : Set.powersetCard (Fin n) m => doubledSectorEnergy K ≤ bound
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  suffices ∑ K : {K // ¬good K},
      compound m (pascalMatrix n) I.val K.val * compound m (pascalMatrix n) J.val K.val = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro K _
  have hzero : compound m (pascalMatrix n) I.val K.val = 0 := by
    by_contra hn
    exact K.property ((sectorEnergy_le (pascalSupport hn)).trans I.property)
  rw [hzero, zero_mul]

/-- The restricted matrix of Pascal minors has determinant one, including ties in energy. -/
theorem sectorPascal_det (n m bound : ℕ) : (sectorPascal n m bound).det = 1 := by
  classical
  let grade : EnergySector n m bound → ℕᵒᵈ := fun I => doubledSectorEnergy I.val
  have htri : (sectorPascal n m bound).BlockTriangular grade := by
    intro I J hlt
    by_contra hn
    exact (not_lt_of_ge (sectorEnergy_le (pascalSupport hn))) hlt
  have hblocks (k : ℕᵒᵈ) : (sectorPascal n m bound).toSquareBlock grade k = 1 := by
    ext I J
    rw [Matrix.one_apply]
    split_ifs with hIJ
    · subst J
      exact pascalMinor_diagonal _ (ofFinEmbEquiv.symm I.val.val).strictMono
    · by_contra hn
      have hne : J.val.val ≠ I.val.val :=
        fun heq => hIJ (Subtype.ext (Subtype.ext heq.symm))
      have hlt := sectorEnergy_lt hne (pascalSupport hn)
      have heq : doubledSectorEnergy I.val.val = doubledSectorEnergy J.val.val :=
        I.property.trans J.property.symm
      omega
  simp [htri.det, hblocks]

/-- Equation (B.1)'s integral pairing in each fixed-cardinality sector is unimodular. -/
theorem sectorPairing_isUnit (n m bound : ℕ) : IsUnit (sectorPairing n m bound) := by
  classical
  have hgram : (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ)) =
      pascalMatrix n * (pascalMatrix n)ᵀ := by
    ext i j
    exact (pascalGram n i j).symm
  have hfactor : sectorPairing n m bound =
      Matrix.diagonal (fun I : EnergySector n m bound => crossingRowSign I.val) *
        (sectorPascal n m bound * (sectorPascal n m bound)ᵀ) := by
    rw [← sectorPascal_gram]
    ext I J
    rw [Matrix.diagonal_mul]
    simp only [sectorPairing, hgram, Matrix.submatrix_apply]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sectorPascal_det,
    Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.prod_univ_iff.mpr fun I => isUnit_one.neg.pow _

/-- The simultaneous pairing on every nonempty state under the energy cutoff has
an integral inverse. -/
theorem crossingPairing_isUnit (n bound : ℕ) : IsUnit (crossingPairing n bound) :=
  (Pi.isUnit_iff.mpr fun m : Fin n => sectorPairing_isUnit n (m.val + 1) bound).map
    (Matrix.blockDiagonal'RingHom (fun m : Fin n => EnergySector n (m.val + 1) bound) ℤ)

private theorem mixFactors {I K : Type*} [Fintype I] [Fintype K]
    (w : I → ℤ) (f : K → I → ℤ) (g : K → ℤ) :
    ∑ k, (∑ i, w i * f k i) * g k = ∑ i, w i * ∑ k, f k i * g k := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Apply the inverse of the integral pairing on the first index in both crossing
families. This preserves the original two index sets of factors. -/
theorem normalizeCrossing {X Y K L : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype K] [Fintype L]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (G : Matrix X X ℤ) (hG : IsUnit G)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = G i j * (if α = β then 1 else 0)) :
    ∃ (a' : K → X → Y → ℤ) (c' : L → X → Y → ℤ),
      ∀ i j α β, ∑ k, a' k i α * b k j β + ∑ l, c' l i β * d l j α
        = (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  obtain ⟨u, rfl⟩ := hG
  let H : Matrix X X ℤ := ↑u⁻¹
  refine ⟨fun k i α => ∑ t, H i t * a k t α, fun l i β => ∑ t, H i t * c l t β, ?_⟩
  intro i j α β
  rw [mixFactors (H i) (fun k t => a k t α) (fun k => b k j β),
      mixFactors (H i) (fun l t => c l t β) (fun l => d l j α)]
  simp_rw [← Finset.sum_add_distrib, ← mul_add, h, ← mul_assoc, ← Finset.sum_mul]
  have hHG : H * (u : Matrix X X ℤ) = 1 := Units.inv_mul u
  exact congrArg (fun v : ℤ => v * (if α = β then 1 else 0))
    (by simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG i) j)

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ExteriorLevelRates
section

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace ExteriorLevelRates

theorem choose_up_mul (Q b : ℕ) :
    Q.choose (b + 1) * (b + 1) = (Q - b) * Q.choose b := by
  simpa only [Nat.mul_comm (Q.choose b)] using Nat.choose_succ_right_eq Q b

theorem choose_down_mul {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    Q.choose (b - 1) * (Q - b + 1) = b * Q.choose b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simpa only [Nat.add_one_sub_one, show Q - (a + 1) + 1 = Q - a by omega,
    Nat.mul_comm (a + 1)] using (Nat.choose_succ_right_eq Q a).symm

/-- The exact upward dimension ratio in (A.2). -/
theorem choose_up_ratio {Q b : ℕ} (hQ : b ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q - b : ℕ) : ℝ) / (b + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_up_mul Q b

/-- The exact downward dimension ratio in (A.2). -/
theorem choose_down_ratio {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    (Q.choose (b - 1) : ℝ) / Q.choose b = (b : ℝ) / (((Q - b : ℕ) : ℝ) + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_down_mul hb hQ

private theorem ratio_bounds {a b y z : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hy : b ≤ y) (hy' : y ≤ b + 1) (hz : a ≤ z) (hz' : z ≤ a + 1) :
    z / y / 4 ≤ a / (b + 1) ∧ a / (b + 1) ≤ z / y := by
  constructor
  · calc
      z / y / 4 = (z / 2) / (2 * y) := by ring
      _ ≤ a / (b + 1) := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact div_le_div₀ (by linarith) hz (by linarith) hy'

/-- Both adjacent binomial ratios attain their target to within a factor of four. -/
theorem level_bounds {Q : ℕ} {x : ℝ} (hQ : 2 ≤ Q) (hlo : 1 / Q ≤ x) (hhi : x ≤ Q) :
    let b := level Q x
    let up := (Q.choose (b + 1) : ℝ) / Q.choose b
    let down := (Q.choose (b - 1) : ℝ) / Q.choose b
    1 ≤ b ∧ b < Q ∧ (x / 4 ≤ up ∧ up ≤ x) ∧ (x⁻¹ / 4 ≤ down ∧ down ≤ x⁻¹) := by
  let b := level Q x
  let y : ℝ := (Q + 1) / (1 + x)
  let z : ℝ := Q + 1 - y
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hden : 0 < 1 + x := by linarith
  have hy : 1 ≤ y := (le_div_iff₀ hden).2 (by linarith)
  have hyQ : y ≤ Q := by
    have := (div_le_iff₀ (show 0 < (Q : ℝ) by linarith)).1 hlo
    exact (div_le_iff₀ hden).2 (by nlinarith)
  have hb : 1 ≤ b := le_min ((Nat.one_le_floor_iff y).2 hy) (by omega)
  have hbQ : b < Q := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hby : (b : ℝ) ≤ y := by
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hyb : y ≤ b + 1 := by
    by_cases h : ⌊y⌋₊ ≤ Q - 1
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_left h]
      exact (Nat.lt_floor_add_one y).le
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_right (by omega), Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
      linarith
  have ha : (1 : ℝ) ≤ (Q - b : ℕ) := by exact_mod_cast (show 1 ≤ Q - b by omega)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haz : ((Q - b : ℕ) : ℝ) ≤ z := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z]; linarith
  have hza : z ≤ ((Q - b : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z]; linarith
  have hxy : z / y = x := by
    apply (div_eq_iff (by linarith : y ≠ 0)).2
    have h : y * (1 + x) = Q + 1 := div_mul_cancel₀ _ hden.ne'
    dsimp [z]; nlinarith
  have hinv : y / z = x⁻¹ := by rw [← hxy, inv_div]
  refine ⟨hb, hbQ, ?_, ?_⟩
  · rw [choose_up_ratio hbQ.le, ← hxy]
    exact ratio_bounds ha hb' hby hyb haz hza
  · rw [choose_down_ratio hb hbQ.le, ← hinv]
    exact ratio_bounds hb' ha haz hza hby hyb

private theorem log_bounds {q v r : ℝ} (hq : 1 < q) (h : q ^ v / 4 ≤ r ∧ r ≤ q ^ v) :
    v - Real.logb q 4 ≤ Real.logb q r ∧ Real.logb q r ≤ v := by
  have hq' : 0 < q := by linarith
  have hp := Real.rpow_pos_of_pos hq' v
  have hlow := Real.logb_le_logb_of_le hq (by positivity) h.1
  have hhigh := Real.logb_le_logb_of_le hq (lt_of_lt_of_le (by positivity) h.1) h.2
  rw [Real.logb_div hp.ne' (by norm_num), Real.logb_rpow hq' hq.ne'] at hlow
  rw [Real.logb_rpow hq' hq.ne'] at hhigh
  exact ⟨hlow, hhigh⟩

/-- The error in each *unnormalized* logarithm is at most `logb q 4` for every positive `n`. -/
theorem powerLevel_log_bounds {q n : ℕ} {s : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hs₀ : -1 ≤ s) (hs₁ : s ≤ 1) :
    let Q := q ^ n
    let b := powerLevel q s n
    let up := Real.logb q ((Q.choose (b + 1) : ℝ) / Q.choose b)
    let down := Real.logb q ((Q.choose (b - 1) : ℝ) / Q.choose b)
    1 ≤ b ∧ b < Q ∧
      (s * n - Real.logb q 4 ≤ up ∧ up ≤ s * n) ∧
      ((-s) * n - Real.logb q 4 ≤ down ∧ down ≤ (-s) * n) := by
  have hQ : 2 ≤ q ^ n := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hn)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlo := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : -(n : ℝ) ≤ s * n)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : s * n ≤ (n : ℝ))
  rw [Real.rpow_neg hq₀.le, Real.rpow_natCast, ← Nat.cast_pow, ← one_div] at hlo
  rw [Real.rpow_natCast, ← Nat.cast_pow] at hhi
  obtain ⟨hb, hbQ, hup, hdown⟩ := level_bounds hQ hlo hhi
  refine ⟨hb, hbQ, log_bounds hq' hup, log_bounds hq' ?_⟩
  rwa [neg_mul, Real.rpow_neg hq₀.le]

/-- The three exterior dimensions used in (A.2) are all positive. -/
theorem choose_adjacent_pos {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b < Q) :
    0 < Q.choose b ∧ 0 < Q.choose (b + 1) ∧ 0 < Q.choose (b - 1) :=
  ⟨Nat.choose_pos hbQ.le, Nat.choose_pos hbQ, Nat.choose_pos (by omega)⟩

end ExteriorLevelRates

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedPowers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v}

variable [Field k] [Fintype J]

/-- The regrouped marked array and the product of the original tensors have
mutually invertible local changes of basis, including for the zeroth power. -/
theorem marked_power_mutual (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
    (a : J) (T : ((j : J) → B j) → I → k) (n : ℕ) :
    let P := marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)
    let U := tensorFamilyProduct (fun _ : Fin n ↦ marked B I a T)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (Fin n → B j × (j = a → I)) ≃ (Fin n → B j) × (j = a → Fin n → I) :=
    { toFun := fun x ↦ (fun t ↦ (x t).1, fun h t ↦ (x t).2 h)
      invFun := fun x t ↦ (x.1 t, fun h ↦ x.2 h t)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Spectral values of the regrouped marked table are the powers of the values
at the original placement. -/
theorem SpectralPoint.value_markedPower (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)) =
      F.value (marked B I a T) ^ n := by
  rw [F.value_eq_of_mutual (marked_power_mutual B I a T n), F.value_tensorFamilyProduct]
  simp

/-- Relabeling the marked index preserves the tensor up to invertible local
changes of basis. The background coordinates are arbitrary. -/
theorem marked_reindex_mutual (B : J → Type) [∀ j, Fintype (B j)] {I K : Type}
    [Fintype I] [Fintype K] (e : I ≃ K) (a : J) (T : ((j : J) → B j) → I → k) :
    Restricts (marked B I a T) (marked B K a (fun b i ↦ T b (e.symm i))) ∧
      Restricts (marked B K a (fun b i ↦ T b (e.symm i))) (marked B I a T) := by
  let f (j : J) : (B j × (j = a → K)) ≃ (B j × (j = a → I)) :=
    { toFun := fun x ↦ (x.1, fun h ↦ e.symm (x.2 h))
      invFun := fun x ↦ (x.1, fun h ↦ e (x.2 h))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  exact restricts_of_reindex f (fun _ ↦ rfl)

/-- The coefficient table with the marked tuples numbered from zero to `q ^ n - 1`
has the original spectral value to the `n`th power at every placement. -/
theorem SpectralPoint.value_markedPower_fin (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin (Fintype.card I ^ n)) a
      (fun b i ↦ markedPowerTable n T b ((markedPowerIndex I n).symm i))) =
        F.value (marked B I a T) ^ n := by
  rw [← F.value_eq_of_mutual (marked_reindex_mutual _ (markedPowerIndex I n) a (markedPowerTable n T))]
  exact F.value_markedPower B I a T n

open VPVNP.ExteriorLevelRates

/-- Moving the index in both directions puts the balancing exponent in the
interval of exponents attainable by exterior powers. -/
theorem relocation_log_bounds {q : ℕ} {y z t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (hzy : z ≤ (q : ℝ) ^ t * y) (hyz : y ≤ (q : ℝ) ^ t * z) :
    -1 ≤ Real.logb q (z / y) / t ∧ Real.logb q (z / y) / t ≤ 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have upper := (Real.logb_le_iff_le_rpow hq' (div_pos hz hy)).2 ((div_le_iff₀ hy).2 hzy)
  have lower := (Real.logb_le_iff_le_rpow hq' (div_pos hy hz)).2 ((div_le_iff₀ hz).2 hyz)
  rw [Real.logb_div hz.ne' hy.ne'] at upper ⊢
  rw [Real.logb_div hy.ne' hz.ne'] at lower
  exact ⟨(le_div_iff₀ ht).2 (by linarith), (div_le_iff₀ ht).2 (by linarith)⟩

/-- Compare a contribution from one endpoint to the target using its
logarithmic dimension bound. -/
private theorem exterior_term_le {q a d w e m : ℝ} {n : ℕ}
    (hq : 1 < q) (ha : 0 < a) (hd : 0 < d) (hw : 0 < w) (he : 0 ≤ e)
    (hlog : Real.logb q d ≤ m * n)
    (hbal : Real.logb q a + e * m = Real.logb q w) :
    a ^ n * d ^ e ≤ w ^ n := by
  by_contra! h
  have hstrict := (Real.logb_lt_logb_iff hq (pow_pos hw n)
    (mul_pos (pow_pos ha n) (Real.rpow_pos_of_pos hd _))).2 h
  rw [Real.logb_mul (pow_ne_zero _ ha.ne') (Real.rpow_pos_of_pos hd _).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hd, ← hbal] at hstrict
  nlinarith only [hstrict, mul_le_mul_of_nonneg_left hlog he]

/-- The positive powers and the two adjacent binomial ratios imply the
geometric interpolation inequality for the marked tensor. -/
theorem relocation_of_power_bounds {q : ℕ} {x y z u t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hs₀ : -1 ≤ Real.logb q (z / y) / t) (hs₁ : Real.logb q (z / y) / t ≤ 1)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ b : ℕ, 1 ≤ b → b < q ^ n →
      x ^ n ≤ y ^ n * (((q ^ n).choose (b + 1) : ℝ) / (q ^ n).choose b) ^ ((1 - u) * t) +
        z ^ n * (((q ^ n).choose (b - 1) : ℝ) / (q ^ n).choose b) ^ (u * t)) :
    x ≤ z ^ (1 - u) * y ^ u := by
  let w := z ^ (1 - u) * y ^ u
  let s := Real.logb q (z / y) / t
  have hw : 0 < w := mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hy _)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hst : t * s = Real.logb q z - Real.logb q y := by
    dsimp [s]
    rw [Real.logb_div hz.ne' hy.ne']
    field_simp
  have hwlog : Real.logb q w = (1 - u) * Real.logb q z + u * Real.logb q y := by
    dsimp [w]
    rw [Real.logb_mul (Real.rpow_pos_of_pos hz _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hz, Real.logb_rpow_eq_mul_logb_of_pos hy]
  by_contra! hx
  obtain ⟨n, hn', hn⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hw).2 hx)).eventually_gt_atTop 2)).exists
  change 2 < (x / w) ^ n at hn
  let b := powerLevel q s n
  obtain ⟨hb, hbQ, ⟨_, hup⟩, ⟨_, hdown⟩⟩ := powerLevel_log_bounds hq hn' hs₀ hs₁
  obtain ⟨hbpos, huppos, hdownpos⟩ := choose_adjacent_pos hb hbQ
  have hden : (0 : ℝ) < (q ^ n).choose b := by exact_mod_cast hbpos
  have hup_pos : (0 : ℝ) < (q ^ n).choose (b + 1) := by exact_mod_cast huppos
  have hdown_pos : (0 : ℝ) < (q ^ n).choose (b - 1) := by exact_mod_cast hdownpos
  have hup_term := exterior_term_le hq' hy (div_pos hup_pos hden) hw
    (mul_nonneg (sub_nonneg.mpr hu₁) ht.le) hup (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  have hdown_term := exterior_term_le hq' hz (div_pos hdown_pos hden) hw
    (mul_nonneg hu₀ ht.le) hdown (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  rw [div_pow, lt_div_iff₀ (pow_pos hw n)] at hn
  linarith only [hn, hpow n hn' b hb hbQ, hup_term, hdown_term]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifOrdinarySum
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- A finite direct sum dominating the demand yields an ordinary sum identity
with exactly the same indices, in the demand's given coordinate spaces. -/
theorem ordinary_sum_of_class_le_finset {ι : Type*} (s : Finset ι)
    (X : Tensor.{u,v,0} k J) (Y : ι → Tensor.{u,v,0} k J)
    (h : ofTensor X ≤ ∑ i ∈ s, ofTensor (Y i)) :
    ∃ L : ∀ i j, X.Basis j → (Y i).Basis j → k, X.coeff = ∑ i ∈ s, applyLocal (L i) (Y i).coeff := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    simp only [Finset.sum_empty] at h ⊢
    exact ⟨fun _ _ _ _ => 0, (zero_restricts_iff X).1 h⟩
  | insert a s ha ih =>
    obtain ⟨U, hU⟩ := ofTensor_surjective (∑ i ∈ s, ofTensor (Y i))
    rw [Finset.sum_insert ha, ← hU, ← ofTensor_directSum] at h
    obtain ⟨M, hM⟩ := (ofTensor_le_iff _ _).1 h
    let left := fun j c b => M j c (Sum.inl b)
    let right := fun j c b => M j c (Sum.inr b)
    let R : Tensor.{u,v,0} k J := .mk X.Basis X.finiteBasis (applyLocal right U.coeff)
    have hR : ofTensor R ≤ ∑ i ∈ s, ofTensor (Y i) := hU ▸ ⟨right, rfl⟩
    obtain ⟨N, hN⟩ := ih R hR
    let L := Function.update N a left
    refine ⟨L, ?_⟩
    calc
      X.coeff = applyLocal left (Y a).coeff + R.coeff :=
        hM.symm.trans (applyLocal_directSum (Y a) U M)
      _ = applyLocal (L a) (Y a).coeff + ∑ i ∈ s, applyLocal (L i) (Y i).coeff := by
        rw [hN]
        congr 1
        · simp [L]
        · exact Finset.sum_congr rfl fun i hi => by simp [L, ne_of_mem_of_not_mem hi ha]
      _ = _ := by rw [Finset.sum_insert ha]

/-- The direct-sum restriction in the fixed-motif comparison gives one
ordinary summand for each supply tensor. -/
theorem ordinary_sum_of_class_le {ι : Type*} [Fintype ι]
    (X : Tensor.{u,v,0} k J) (Y : ι → Tensor.{u,v,0} k J)
    (h : ofTensor X ≤ ∑ i, ofTensor (Y i)) :
    ∃ L : ∀ i j, X.Basis j → (Y i).Basis j → k, X.coeff = ∑ i, applyLocal (L i) (Y i).coeff :=
  ordinary_sum_of_class_le_finset Finset.univ X Y h

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGreedy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The result of the scan has value no greater than any other index. -/
theorem firstMinimum_le {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β)
    (i : Fin (n+1)) : f (firstMinimum f) ≤ f i := by
  cases h : (List.finRange (n+1)).argmin f with
  | none =>
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp h] at hm
    contradiction
  | some j =>
    simpa only [firstMinimum,h,Option.getD_some] using
      List.le_of_mem_argmin (List.mem_finRange i) (show j ∈ (List.finRange (n+1)).argmin f from h)

namespace Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Nonempty L]

end Balancing
end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectrumCompactness
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

open scoped NNReal
open Set

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- The defining conditions of spectral points are closed under pointwise limits. -/
theorem isClosed_range_value : IsClosed (range (value (k := k) (J := J))) := by
  let A := Tensor.{u,v,0} k J
  have hrange : range (value (k := k) (J := J)) =
      {f : A → ℝ≥0 | (∀ Y X, Restricts Y X → f X ≤ f Y) ∧ f unit = 1 ∧
        (∀ T, T.coeff = 0 → f T = 0) ∧
        (∀ T U, f (directSum T U) = f T + f U) ∧
        (∀ T U, f (tensorProduct T U) = f T * f U)} := by
    ext f
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨fun _ _ h ↦ F.monotone h, F.value_unit, F.value_zero,
        F.value_directSum, F.value_tensorProduct⟩
    · rintro ⟨hm, hu, hz, hs, hp⟩
      exact ⟨⟨f, fun {Y X} ↦ hm Y X, hu, hz, hs, hp⟩, rfl⟩
  rw [hrange]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun Y ↦ isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply X) (continuous_apply Y)).inter ?_
  refine (isClosed_eq (continuous_apply unit) continuous_const).inter ?_
  refine (isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply T) continuous_const).inter ?_
  exact (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
    (continuous_apply (directSum T U)) ((continuous_apply T).add (continuous_apply U))).inter
    (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
      (continuous_apply (tensorProduct T U)) ((continuous_apply T).mul (continuous_apply U)))

/-- The spectrum of tensors on a finite nonempty party set is compact for the
topology of pointwise convergence. -/
theorem isCompact_range_value [Nonempty J] : IsCompact (range (value (k := k) (J := J))) := by
  let bound (T : Tensor.{u,v,0} k J) : ℝ≥0 := ↑(∏ j, Fintype.card (T.Basis j) : ℕ)
  have hc := isCompact_pi_infinite (fun T ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := bound T))
  apply hc.of_isClosed_subset isClosed_range_value
  rintro _ ⟨F, rfl⟩ T
  exact ⟨zero_le, F.value_le_basis_product T⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrassmannFourPoint
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open VPVNP.SpectralGeometry

variable {V : Type*}

/-- Scaling squared distances by any nonnegative factor preserves the closed
four-point conditions. Only the midpoint case of the segment inequality is needed. -/
theorem scaledDistSq_mem_catZeroArrays {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (x : V → X) {s : ℝ} (hs : 0 ≤ s) :
    (fun i j => s * dist (x i) (x j) ^ 2) ∈ catZeroArrays V := by
  let D (i j : V) := s * dist (x i) (x j) ^ 2
  have hmid (a c : V) : ∃ w : X, ∀ b : V,
      (√s * dist (x b) w) ^ 2 ≤ midpointUpper D a b c := by
    obtain ⟨w, hw⟩ := h (x a) (x c) (1 / 2) (by norm_num) (by norm_num)
    refine ⟨w, fun b => ?_⟩
    have hb := hw (x b)
    rw [dist_comm (x b) (x a)] at hb
    rw [mul_pow, Real.sq_sqrt hs]
    unfold midpointUpper D
    linarith only [mul_le_mul_of_nonneg_left hb hs]
  refine ⟨fun i j => mul_nonneg hs (sq_nonneg _), fun i j => ?_, fun i => by simp, ?_, ?_⟩
  · dsimp
    rw [dist_comm]
  · intro a b c
    obtain ⟨w, hw⟩ := hmid a c
    exact (sq_nonneg _).trans (hw b)
  · intro a b c d
    obtain ⟨w, hw⟩ := hmid a c
    rw [Real.sqrt_mul hs, Real.sqrt_sq dist_nonneg]
    calc
      √s * dist (x b) (x d) ≤ √s * (dist (x b) w + dist (x d) w) := by
        rw [dist_comm (x d) w]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (Real.sqrt_nonneg _)
      _ = √s * dist (x b) w + √s * dist (x d) w := mul_add _ _ _
      _ ≤ _ := add_le_add (Real.le_sqrt_of_sq_le (hw b)) (Real.le_sqrt_of_sq_le (hw d))

theorem quadBounds_of_mem_catZeroArrays {D : V → V → ℝ} (h : D ∈ catZeroArrays V) :
    QuadBounds D := by
  obtain ⟨hn, hs, hd, hm, ht⟩ := h
  have hdefect (a b c d : V) :
      D a c + D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        D a b + D b c + D c d + D d a := by
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr (ht a b c d)
    rw [Real.sq_sqrt (hn b d)] at hsq
    have hbound : D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        2 * midpointUpper D a b c + 2 * midpointUpper D a d c := by
      nlinarith only [hsq, Real.sq_sqrt (hm a b c), Real.sq_sqrt (hm a d c)]
    unfold midpointUpper at *
    linarith only [hbound, hs d c, hs a d]
  have hsum (a b c d : V)
      (he : D a c + D b d = D a b + D b c + D c d + D d a) :
      D a b + D b c = D c d + D d a := by
    have hz : (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 = 0 :=
      le_antisymm (by linarith only [he, hdefect a b c d]) (sq_nonneg _)
    have heq : √(midpointUpper D a b c) = √(midpointUpper D a d c) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have heq' := (Real.sqrt_inj (hm a b c) (hm a d c)).mp heq
    unfold midpointUpper at heq'
    linarith only [heq', hs d c, hs a d]
  refine ⟨hn, hs, hd, fun a b c d => ?_, fun a b c d he => ?_⟩
  · linarith only [hdefect a b c d, sq_nonneg (√(midpointUpper D a b c) -
      √(midpointUpper D a d c))]
  · have h₁ := hsum a b c d he
    have h₂ := hsum b c d a (by linarith only [he, hs c a])
    constructor <;> linarith only [h₁, h₂]

end Grassmann

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrassmannGeometry
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [PseudoMetricSpace X]

private theorem distance_quadBounds (h : HasCATZeroSegments X) :
    Grassmann.QuadBounds (fun a b : X => dist a b ^ 2) := by
  have hbound := Grassmann.quadBounds_of_mem_catZeroArrays
    (Grassmann.scaledDistSq_mem_catZeroArrays h (id : X → X) zero_le_one)
  simpa only [id_eq, one_mul] using hbound

/-- The squared quadrilateral inequality (4.3), with cyclic vertices `a,b,c,d`. -/
theorem quadrilateral_sq (h : HasCATZeroSegments X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  (distance_quadBounds h).quad a b c d

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedMove
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w

variable {k : Type u} {J : Type v} [Fintype J]

/-- An identity wire supplies a local restriction moving the marked index
from `b` to `a`, over any commutative semiring. -/
theorem marked_restricts_move [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a b : J) (T : ((j : J) → B j) → I → k) :
    Restricts (tensorProduct (marked B I b T) (wire a b I)) (marked B I a T) := by
  classical
  let L (j : J) (out : B j × (j = a → I))
      (p : (B j × (j = b → I)) × ((j = a → I) × (j = b → I))) : k :=
    if out.1 = p.1.1 ∧ (∀ h, out.2 h = p.2.1 h) ∧ (∀ h, p.1.2 h = p.2.2 h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let i := (out a).2 rfl
  let lift (j : J) : (B j × (j = b → I)) × ((j = a → I) × (j = b → I)) :=
    (((out j).1, fun _ ↦ i), (fun _ ↦ i, fun _ ↦ i))
  simp only [applyLocal, tensorProduct, marked, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single lift]
  · have h : ∀ j : J, (out j).1 = (lift j).1.1 ∧
        (∀ h : j = a, (out j).2 h = (lift j).2.1 h) ∧
        (∀ h : j = b, (lift j).1.2 h = (lift j).2.2 h) :=
      fun _ ↦ ⟨rfl, by rintro rfl; rfl, fun _ ↦ rfl⟩
    rw [ite_eq_left h, ite_eq_left (show (lift a).2.1 rfl = (lift b).2.2 rfl from rfl), mul_one, one_mul]
  · intro x _ hx
    split_ifs with hloc hw
    · exfalso
      apply hx
      have ha : (x a).2.1 rfl = i := ((hloc a).2.1 rfl).symm
      have hb : (x b).2.2 rfl = i := hw.symm.trans ha
      funext j
      refine Prod.ext (Prod.ext ((hloc j).1.symm) ?_) (Prod.ext ?_ ?_)
      · funext h
        subst j
        exact ((hloc b).2.2 rfl).trans hb
      · funext h
        subst j
        exact ha
      · funext h
        subst j
        exact hb
    all_goals simp
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)
variable (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
variable (a b : J) (T : ((j : J) → B j) → I → k)

/-- The wire's spectral value bounds the factor required to move a marked index. -/
theorem value_marked_le_wire_mul :
    F.value (marked B I a T) ≤ F.value (wire a b I) * F.value (marked B I b T) := by
  simpa only [F.value_tensorProduct, mul_comm] using F.monotone (marked_restricts_move B I a b T)

/-- The elementary index-moving bound of Appendix A.2. -/
theorem value_marked_move_le [Nonempty I] :
    (F.value (marked B I a T) : ℝ) ≤ (Fintype.card I : ℝ) ^ F.wireDistance a b *
      (F.value (marked B I b T) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (F.value_marked_le_wire_mul B I a b T)
  rw [NNReal.coe_mul, F.value_wire_equiv a b (Fintype.equivFin I),
    F.value_wire_eq_rpow a b Fintype.card_pos] at h
  exact h

/-- Vanishing of the marked tensor's spectral value is independent of the placement. -/
theorem value_marked_eq_zero_iff :
    F.value (marked B I a T) = 0 ↔ F.value (marked B I b T) = 0 := by
  constructor
  · intro h
    have H := F.value_marked_le_wire_mul B I b a T
    simpa [h] using H
  · intro h
    have H := F.value_marked_le_wire_mul B I a b T
    simpa [h] using H

/-- Moving a marked index between parties at zero wire distance preserves its value. -/
theorem value_marked_eq_of_dist_zero (hab : F.wireDistance a b = 0) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have hz (j : J) : F.value (marked B I j T) = 0 :=
      F.value_zero _ (funext fun x ↦ isEmptyElim ((x j).2 rfl))
    rw [hz, hz]
  · have h₁ := F.value_marked_move_le B I a b T
    have h₂ := F.value_marked_move_le B I b a T
    rw [F.wireDistance_comm b a, hab, Real.rpow_zero, one_mul] at h₂
    rw [hab, Real.rpow_zero, one_mul] at h₁
    exact NNReal.coe_injective (le_antisymm h₁ h₂)

/-- The placement of a one-dimensional marked index has no effect on its value. -/
theorem value_marked_eq_of_card_one (hI : Fintype.card I = 1) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (hI ▸ Nat.one_pos)
  have h₁ := F.value_marked_move_le B I a b T
  have h₂ := F.value_marked_move_le B I b a T
  simp only [hI, Nat.cast_one, Real.one_rpow, one_mul] at h₁ h₂
  exact NNReal.coe_injective (le_antisymm h₁ h₂)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpanningStar
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

open scoped NNReal

variable {k : Type u} {J : Type v} [Fintype J]

/-- At each party keep the basis vectors whose incident wire labels are all
the output coordinate. Along a spanning star these restrictions impose the
all-parties diagonal. -/
theorem starNetwork_restricts_diagonal [CommSemiring k] {E : Type*} [Fintype E]
    (center : J) (leaf : E → J) (hcover : Function.Surjective leaf)
    (I : Type w) [Fintype I] :
    Restricts (wireNetwork (k := k) (fun _ ↦ center) leaf (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) (fun _ : E ↦ center) leaf (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨x center, fun j ↦ by obtain ⟨e, rfl⟩ := hcover j; exact (h e).symm⟩
  · rintro ⟨i, hi⟩ e
    exact (hi center).trans (hi (leaf e)).symm

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)

/-- The total wire distance along the spanning star is at least one. -/
theorem one_le_sum_wireDistance (center : J) : 1 ≤ ∑ j, F.wireDistance center j := by
  have : Nonempty J := ⟨center⟩
  let leaf := (Fintype.equivFin J).symm
  have h := F.monotone (starNetwork_restricts_diagonal (k := k) center leaf leaf.surjective (Fin 2))
  rw [F.value_diagonal_fin, F.value_wireNetwork] at h
  have hprod : (2 : ℝ) ≤ ∏ i, F.wireDimension center (leaf i) 2 := by
    change (2 : ℝ) ≤ ∏ i, (F.value (wire center (leaf i) (Fin 2)) : ℝ)
    exact_mod_cast h
  have hpos (j : J) : 0 < F.wireDimension center j 2 :=
    zero_lt_one.trans_le (F.one_le_wireDimension center j (by decide))
  have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hprod
  rw [Real.log_prod fun i _ ↦ (hpos (leaf i)).ne',
    leaf.sum_comp (fun j ↦ Real.log (F.wireDimension center j 2))] at hlog
  simp only [wireDistance, ← Finset.sum_div]
  exact (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

include F in
/-- A nonempty party set admitting a spectral point has at least two parties.
For a singleton, the star sum would vanish. -/
theorem nontrivial_parties [Nonempty J] : Nontrivial J := by
  by_contra! h
  have : Subsingleton J := h
  let center : J := Classical.ofNonempty
  have hzero (j : J) : F.wireDistance center j = 0 := by
    rw [Subsingleton.elim center j, F.wireDistance_self]
  simpa only [hzero, Finset.sum_const_zero, not_le.mpr zero_lt_one] using
    F.one_le_sum_wireDistance center

/-- The sharp normalization bound for the diameter of any configuration whose
labels cover all parties. -/
theorem inv_card_sub_one_le_wire_diameter {ι : Type*} [Fintype ι] [Nonempty ι]
    (label : ι → J) (hlabel : Function.Surjective label) (hcard : 1 < Fintype.card J) :
    1 / ((Fintype.card J : ℝ) - 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2)) := by
  classical
  let c : ι := Classical.ofNonempty
  let center := label c
  let diam := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
  have hdist (j : J) : F.wireDistance center j ≤ diam := by
    obtain ⟨i, rfl⟩ := hlabel j
    exact Finset.le_sup' (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
      (Finset.mem_univ (c, i))
  have hpos : (0 : ℝ) < Fintype.card J - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  apply (div_le_iff₀ hpos).mpr
  calc
    1 ≤ ∑ j, F.wireDistance center j := F.one_le_sum_wireDistance center
    _ = ∑ j ∈ Finset.univ.erase center, F.wireDistance center j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ center), F.wireDistance_self, add_zero]
    _ ≤ ∑ _j ∈ Finset.univ.erase center, diam := Finset.sum_le_sum fun j _ ↦ hdist j
    _ = diam * ((Fintype.card J : ℝ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ center),
        Finset.card_univ, mul_comm]

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ConfigurationLimits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Set
open scoped Topology

/-- A nonzero coordinatewise limit of scaled configurations is realized by a
point of the same compact spectrum at a positive scale. The coordinates can
be the ordered pairs of a finite label set. -/
theorem exists_scaled_configuration_limit {ι K : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace K] {spectrum : Set K} (hcompact : IsCompact spectrum)
    (wire : K → ι → ℝ) (hwire : ∀ i, Continuous (fun k ↦ wire k i))
    {x : ℕ → K} {r : ℕ → ℝ} (hx : ∀ m, x m ∈ spectrum) (hr : ∀ m, 0 ≤ r m)
    {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty (wire (x m)))
    {v : ι → ℝ} (hv : v ≠ 0)
    (hlim : ∀ i, Tendsto (fun m ↦ r m * wire (x m) i) atTop (𝓝 (v i))) :
    ∃ k ∈ spectrum, ∃ t : ℝ, 0 < t ∧ ∀ i, t * wire k i = v i := by
  classical
  let diameter (y : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hdiam : Tendsto (fun m ↦ diameter (fun i ↦ r m * wire (x m) i)) atTop
      (𝓝 (diameter v)) :=
    Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ ↦ hlim i
  obtain ⟨U, hU⟩ := hdiam.bddAbove_range
  have hscale (m : ℕ) : r m ∈ Icc 0 (U / δ) := by
    obtain ⟨i, hi, hiδ⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (hnorm m)
    refine ⟨hr m, (le_div_iff₀ hδ).2 ?_⟩
    calc
      r m * δ ≤ r m * wire (x m) i := mul_le_mul_of_nonneg_left hiδ (hr m)
      _ ≤ diameter (fun j ↦ r m * wire (x m) j) := Finset.le_sup' (fun j ↦ r m * wire (x m) j) hi
      _ ≤ U := hU ⟨m, rfl⟩
  let realize (p : K × ℝ) : ι → ℝ := fun i ↦ p.2 * wire p.1 i
  have hrealize : Continuous realize := continuous_pi fun i ↦
    continuous_snd.mul ((hwire i).comp continuous_fst)
  have hclosed : IsClosed (realize '' (spectrum ×ˢ Icc 0 (U / δ))) :=
    ((hcompact.prod isCompact_Icc).image hrealize).isClosed
  have hmem := hclosed.mem_of_tendsto (tendsto_pi_nhds.mpr hlim) <|
    Eventually.of_forall fun m ↦ ⟨(x m, r m), ⟨hx m, hscale m⟩, rfl⟩
  obtain ⟨⟨k, t⟩, ⟨hk, ht⟩, heq⟩ := hmem
  refine ⟨k, hk, t, lt_of_le_of_ne ht.1 ?_, fun i ↦ congrFun heq i⟩
  rintro rfl
  apply hv
  funext i
  simpa [realize] using congrFun heq.symm i

end Spectral

namespace WireTensor.SpectralPoint

open Filter Set
open scoped NNReal Topology

universe u v

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nonempty J]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A nonzero coordinatewise limit of normalized configurations on fixed
parties is realized on the same parties. Labels may repeat. -/
theorem exists_wire_configuration_limit (label : ι → J) (F : ℕ → SpectralPoint k J)
    {r : ℕ → ℝ} (hr : ∀ m, 0 ≤ r m) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ (F m).wireDistance (label i.1) (label i.2)))
    {d : ι × ι → ℝ} (hd : d ≠ 0)
    (hlim : ∀ i : ι × ι, Tendsto (fun m ↦ r m * (F m).wireDistance (label i.1) (label i.2))
      atTop (𝓝 (d i))) :
    ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
      t * G.wireDistance (label i.1) (label i.2) = d i := by
  let extended (g : Tensor.{u,v,0} k J → ℝ≥0) (i : ι × ι) :=
    Real.logb 2 (max 1 (g (wire (label i.1) (label i.2) (Fin 2)) : ℝ))
  have hcontinuous (i : ι × ι) : Continuous (extended · i) := by
    let W := wire (k := k) (label i.1) (label i.2) (Fin 2)
    have hW : Continuous (fun g : Tensor.{u,v,0} k J → ℝ≥0 ↦ (g W : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_apply W)
    exact (continuous_const.max hW).logb
      fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  have hdist (G : SpectralPoint k J) (i : ι × ι) :
      extended G.value i = G.wireDistance (label i.1) (label i.2) := by
    change Real.logb 2 (max 1 (G.wireDimension (label i.1) (label i.2) 2)) = _
    rw [max_eq_right (G.one_le_wireDimension _ _ (by decide))]
    rfl
  obtain ⟨_, ⟨G, rfl⟩, t, ht, hGt⟩ := VPVNP.Spectral.exists_scaled_configuration_limit
    (isCompact_range_value (k := k) (J := J)) extended hcontinuous
    (x := fun m ↦ (F m).value) (fun m ↦ mem_range_self (F m)) hr hδ
    (by simpa only [hdist] using hnorm) hd (by simpa only [hdist] using hlim)
  exact ⟨G, t, ht, by simpa only [hdist] using hGt⟩

omit [Fintype ι] in
/-- After normalization on the used parties, there are finitely many label
patterns. One pattern occurs along an infinite subsequence, so its spectrum
realizes the nonzero limiting configuration. -/
theorem realizes_limit_of_finite_patterns [Finite ι] {P : Type*} [Finite P] (parties : P → Type v)
    [∀ p, Fintype (parties p)] (labels : ∀ p, ι → parties p)
    (hcover : ∀ p, Function.Surjective (labels p)) {d : ι × ι → ℝ} (hd : d ≠ 0)
    (seq : ℕ → ι × ι → ℝ) (hseq : ∃ᶠ m in atTop, ∃ p, Realizes k (labels p) (seq m))
    (hlim : ∀ i, Tendsto (fun m ↦ seq m i) atTop (𝓝 (d i))) :
    ∃ p, Realizes k (labels p) d := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := frequently_exists.mp hseq
  obtain ⟨φ, hφ, hreal⟩ := extraction_of_frequently_atTop hp
  choose G r hr heq using hreal
  have : Nonempty (parties p) := ⟨labels p Classical.ofNonempty⟩
  have hsub (i : ι × ι) : Tendsto
      (fun m ↦ r m * (G m).wireDistance (labels p i.1) (labels p i.2)) atTop (𝓝 (d i)) :=
    ((hlim i).comp hφ.tendsto_atTop).congr fun m ↦ (heq m i).symm
  have hcard := Fintype.one_lt_card_iff_nontrivial.mpr (G 0).nontrivial_parties
  have hden : 0 < (Fintype.card (parties p) : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  exact ⟨p, exists_wire_configuration_limit (labels p) G (fun m ↦ (hr m).le)
    (one_div_pos.mpr hden) (fun m ↦ (G m).inv_card_sub_one_le_wire_diameter _ (hcover p) hcard)
    hd hsub⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SubpartyNormalization
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {I : Type v} {O : Type w} [Field k] [Fintype I] [Nonempty I]
  [Fintype O] (F : SpectralPoint k (I ⊕ O))

omit [Nonempty I] in
/-- Keeping an old wire and adding trivial legs agrees with the same wire
between the included endpoints. -/
private theorem trivialExtension_wire (a b : I) (D : Type) [Fintype D] :
    Restricts (trivialExtension O (wire (k := k) a b D)) (wire (.inl a) (.inl b) D) ∧
    Restricts (wire (.inl a) (.inl b) D) (trivialExtension O (wire (k := k) a b D)) := by
  let e (j : I ⊕ O) :
      (wire (k := k) (Sum.inl a) (Sum.inl b) D).Basis j ≃
        (trivialExtension O (wire (k := k) a b D)).Basis j :=
    match j with
    | .inl i =>
      { toFun := fun x ↦ ⟨fun h ↦ x.1 (congrArg Sum.inl h), fun h ↦ x.2 (congrArg Sum.inl h)⟩
        invFun := fun x ↦ ⟨fun h ↦ x.1 (Sum.inl.inj h), fun h ↦ x.2 (Sum.inl.inj h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    | .inr o =>
      { toFun := fun _ ↦ .unit
        invFun := fun _ ↦ ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
        left_inv := fun x ↦ Prod.ext (funext fun h ↦ nomatch h) (funext fun h ↦ nomatch h)
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro c
  rfl

/-- Each wire on the used parties is a restriction of their local diagonal. -/
theorem wireDistance_le_subpartyExponent (a b : I) :
    F.wireDistance (.inl a) (.inl b) ≤ F.subpartyExponent := by
  have hval : F.wireDimension (.inl a) (.inl b) 2 ≤ F.embeddedValue 2 := by
    change (F.value (wire (.inl a) (.inl b) (Fin 2)) : ℝ) ≤
      F.value (trivialExtension O (diagonal (Fin 2)))
    rw [← F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2))]
    exact F.monotone (trivialExtension_restricts (diagonal_restricts_wire a b (Fin 2)))
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le
  exact Real.log_le_log (zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide))) hval

/-- All wire distances are scaled by the same positive reciprocal diagonal
exponent upon passing to the smaller spectrum. -/
theorem subpartyNormalization_wireDistance (hpos : 0 < F.subpartyExponent) (a b : I) :
    (F.subpartyNormalization hpos).wireDistance a b =
      F.wireDistance (.inl a) (.inl b) / F.subpartyExponent := by
  change Real.log ((F.subpartyNormalization hpos).value (wire a b (Fin 2))) / Real.log 2 =
    (Real.log (F.value (wire (.inl a) (.inl b) (Fin 2))) / Real.log 2) / F.subpartyExponent
  rw [subpartyNormalization_value, F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2)),
    NNReal.coe_rpow, Real.log_rpow]
  · ring
  · exact zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide : 0 < 2))

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireGeodesic
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {X : Type*} [PseudoMetricSpace X]

theorem AtFraction.dist_eq_zero_of_transport (h : FractionTransport X)
    {x y z w : X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : dist z w = 0 := by
  have bound := h ht ht' hz hw
  simp only [dist_self, mul_zero, add_zero] at bound
  exact le_antisymm bound dist_nonneg

/-- Metric separation gives uniqueness at every fraction. -/
theorem atFraction_unique {Y : Type*} [MetricSpace Y] (h : FractionTransport Y)
    {x y z w : Y} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : z = w :=
  dist_eq_zero.mp (hz.dist_eq_zero_of_transport h ht ht' hw)

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SectorSpeeds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set
open scoped Topology

variable {D : Set (ℝ × ℝ)} {X : Type*} [PseudoMetricSpace X] {H : (ℝ × ℝ) → X}

/-- A sufficiently short positive step from an interior point stays in the domain. -/
theorem exists_positive_step_mem {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hN : (fun t : ℝ ↦ p + t • v) ⁻¹' D ∈ 𝓝 0 := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨r, hr, hrD⟩ := exists_Ico_subset_of_mem_nhds hN (exists_gt 0)
  exact ⟨r / 2, by linarith, hrD ⟨by linarith, by linarith⟩⟩

variable (hD : Convex ℝ D) (ht : FractionTransport X)
  (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))

include hH in
private theorem radial_distance_mul {p v : ℝ × ℝ} (hp : p ∈ D) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hy : p + t • v ∈ D) :
    t * dist (H p) (H (p + s • v)) = s * dist (H p) (H (p + t • v)) := by
  have htpos : 0 < t := hs.trans_le hst
  have hr := (hH hp hy (div_nonneg hs.le htpos.le) ((div_le_one htpos).mpr hst)).1
  have heq : (1 - s / t) • p + (s / t) • (p + t • v) = p + s • v := by
    match_scalars <;> field_simp
    all_goals ring
  rw [heq] at hr
  rw [hr]
  field_simp

include hH in
private theorem exists_local_speed {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ a, RadialSpeedAt D H p v a := by
  obtain ⟨r, hr, hrD⟩ := exists_positive_step_mem hp v
  refine ⟨dist (H p) (H (p + r • v)) / r, fun t ht' htv ↦ ?_⟩
  rw [← mul_div_assoc, eq_div_iff hr.ne']
  rcases le_total t r with h | h
  · simpa only [mul_comm (dist _ _) r] using radial_distance_mul hH (interior_subset hp) ht' h hrD
  · simpa only [mul_comm (dist _ _) r] using
      (radial_distance_mul hH (interior_subset hp) hr h htv).symm

include hD ht hH in
private theorem radial_speed_le {p q v : ℝ × ℝ} (hp : p ∈ interior D) (hq : q ∈ interior D)
    {a b : ℝ} (ha : RadialSpeedAt D H p v a) (hb : RadialSpeedAt D H q v b) : b ≤ a := by
  obtain ⟨r, hr, hrv⟩ := exists_positive_step_mem hp v
  obtain ⟨e, he, hze⟩ := exists_positive_step_mem hq (q - p)
  let z := q + e • (q - p)
  let k : ℝ := (1 + e)⁻¹
  have hden : 0 < 1 + e := by linarith
  have hk : 0 < k := inv_pos.mpr hden
  have hk' : k < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqeq : (1 - k) • p + k • z = q := by
    dsimp [z, k]
    match_scalars <;> field_simp
    all_goals ring
  have hveq : (1 - k) • (p + r • v) + k • z = q + ((1 - k) * r) • v := by
    rw [← hqeq]
    module
  have hmem : q + ((1 - k) * r) • v ∈ D := hveq ▸
    hD hrv hze (sub_nonneg.mpr hk'.le) hk.le (by ring)
  have h := ht hk.le hk'.le (hH (interior_subset hp) hze hk.le hk'.le)
    (hH hrv hze hk.le hk'.le)
  rw [hqeq, hveq, dist_self, mul_zero, add_zero, ha r hr hrv,
    hb ((1 - k) * r) (mul_pos (sub_pos.mpr hk') hr) hmem, ← mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hk') hr)).mp h

include hD ht hH in
/-- A single directional speed applies to all positive steps from all interior
base points, including steps that end on the boundary of the domain. -/
theorem exists_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ speed : (ℝ × ℝ) → ℝ, ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ),
      0 < t → x + t • v ∈ D → dist (H x) (H (x + t • v)) = t * speed v := by
  choose speed hs using fun v ↦ exists_local_speed hH hp v
  refine ⟨speed, fun x hx v t ht' htv ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_local_speed hH hx v
  have heq : b = speed v := le_antisymm (radial_speed_le hD ht hH hp hx (hs v) hb)
    (radial_speed_le hD ht hH hx hp hb (hs v))
  rw [← heq]
  exact hb t ht' htv

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RealizedTransport
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {k : Type*} [Field k]

/-- The six-point wire inequality implies the same inequality in any space
whose finite configurations are spectral up to scale. -/
theorem fractionTransport_of_realizable {X : Type*} [PseudoMetricSpace X]
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hX : RealizableConfigurations k X) : FractionTransport X := by
  intro a b c d x y t ht₀ ht₁ hx hy
  let p : Fin 6 → X := ![a,b,c,d,x,y]
  obtain ⟨w⟩ := hX 6 p
  let D (i j : Fin 6) := w.spectrum.wireDistance (w.label i) (w.label j)
  have eqD (i j : Fin 6) : dist (p i) (p j) = w.scale * D i j := w.distances _ _
  have fract {i j z : Fin 6} (h : AtFraction (p i) (p j) t (p z)) :
      @AtFraction _ w.spectrum.wirePseudoMetric (w.label i) (w.label j) t (w.label z) := by
    obtain ⟨hl, hr⟩ := h
    rw [eqD, eqD] at hl hr
    constructor
    · exact mul_left_cancel₀ w.scale_pos.ne' (hl.trans (mul_left_comm _ _ _))
    · exact mul_left_cancel₀ w.scale_pos.ne' (hr.trans (mul_left_comm _ _ _))
  have bound := hwire w.Parties w.spectrum ht₀ ht₁
    (fract (i := 0) (j := 1) (z := 4) hx) (fract (i := 2) (j := 3) (z := 5) hy)
  change D 4 5 ≤ (1-t) * D 0 2 + t * D 1 3 at bound
  change dist (p 4) (p 5) ≤ (1-t) * dist (p 0) (p 2) + t * dist (p 1) (p 3)
  rw [eqD, eqD, eqD]
  calc
    _ ≤ w.scale * ((1-t) * D 0 2 + t * D 1 3) := mul_le_mul_of_nonneg_left bound w.scale_pos.le
    _ = _ := by ring

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralSectorMap
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Convexity of the radial interval gives convexity of the sector. -/
theorem sectorDomain_convex {S : Set ℝ} (hS : Convex ℝ S) : Convex ℝ (sectorDomain S) := by
  intro p hp q hq u v hu hv huv
  refine ⟨add_nonneg (mul_nonneg hu hp.1) (mul_nonneg hv hq.1),
    add_nonneg (mul_nonneg hu hp.2.1) (mul_nonneg hv hq.2.1), ?_⟩
  change u*p.1+v*q.1 + (u*p.2+v*q.2) ∈ S
  rw [show u*p.1+v*q.1 + (u*p.2+v*q.2) = u*(p.1+p.2)+v*(q.1+q.2) by ring]
  exact hS hp.2.2 hq.2.2 hu hv huv

theorem sectorRatio_mul (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    p.2 / (p.1 + p.2) * (p.1 + p.2) = p.2 := by
  by_cases h : p.1 + p.2 = 0
  · have : p.2 = 0 := by linarith
    simp [this]
  · exact div_mul_cancel₀ _ h

theorem sectorPoint_radial_fraction (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ)
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    AtFraction (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2)) (sectorPoint hf a b p) := by
  rw [sectorPoint, dite_eq_left ⟨hp₁, hp₂⟩]
  exact Exists.choose_spec _

/-- Distances from the two ends of the chord at the given radius. -/
theorem sectorPoint_boundary_distances (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p : ℝ × ℝ} (hp : p ∈ sectorDomain S) :
    dist (a (p.1 + p.2)) (sectorPoint hf a b p) = c * p.2 ∧
    dist (sectorPoint hf a b p) (b (p.1 + p.2)) = c * p.1 := by
  obtain ⟨h₁, h₂⟩ := sectorPoint_radial_fraction hf a b p hp.1 hp.2.1
  rw [hc _ hp.2.2] at h₁ h₂
  have he := sectorRatio_mul p hp.1 hp.2.1
  constructor <;> linarith only [h₁, h₂, congrArg (c * ·) he]

/-- The horizontal coordinate axis agrees, up to distance zero, with the first ray. -/
theorem sectorPoint_axis_left (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (a r) (sectorPoint hf a b (r, 0)) = 0 := by
  have hp : (r, 0) ∈ sectorDomain S := ⟨hr, le_rfl, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).1

/-- The vertical coordinate axis agrees, up to distance zero, with the second ray. -/
theorem sectorPoint_axis_right (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (sectorPoint hf a b (0, r)) (b r) = 0 := by
  have hp : (0, r) ∈ sectorDomain S := ⟨le_rfl, hr, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).2

/-- A constant-speed boundary ray carries affine combinations of parameters to fractions. -/
private theorem ray_fraction {S : Set ℝ} {a : ℝ → X} {A : ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    {r s t : ℝ} (hr : r ∈ S) (hs : s ∈ S) (hm : (1 - t) * r + t * s ∈ S)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (a r) (a s) t (a ((1-t)*r+t*s)) := by
  constructor
  · rw [ha _ hr _ hm, ha _ hr _ hs, show r - ((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht]
    ring
  · rw [ha _ hm _ hs, ha _ hr _ hs, show (1-t)*r+t*s - s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
    ring

/-- Interpolating the coordinates of any two points in the sector interpolates their
images at the same fraction. This applies to both boundary and interior points. -/
theorem sectorPoint_atFraction (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (sectorPoint hf a b p) (sectorPoint hf a b q) t
      (sectorPoint hf a b ((1-t) • p + t • q)) := by
  let v := (1-t) • p + t • q
  have v₁ : v.1 = (1-t)*p.1+t*q.1 := rfl
  have v₂ : v.2 = (1-t)*p.2+t*q.2 := rfl
  have vr : v.1+v.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [v₁, v₂]; ring
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hm := hS hp.2.2 hq.2.2 h₀ ht (show 1-t+t = 1 by ring)
  have hv : v ∈ sectorDomain S :=
    ⟨add_nonneg (mul_nonneg h₀ hp.1) (mul_nonneg ht hq.1),
     add_nonneg (mul_nonneg h₀ hp.2.1) (mul_nonneg ht hq.2.1), vr ▸ hm⟩
  have hva := ray_fraction ha hp.2.2 hq.2.2 hm ht ht'
  have hvb := ray_fraction hb hp.2.2 hq.2.2 hm ht ht'
  rw [← vr] at hva hvb
  obtain ⟨w, hw⟩ := hf (sectorPoint hf a b p) (sectorPoint hf a b q) t ht ht'
  have hu := hT ht ht' hva hw
  have hz := hT ht ht' hw hvb
  obtain ⟨hap, hbp⟩ := sectorPoint_boundary_distances hf a b hc hp
  obtain ⟨haq, hbq⟩ := sectorPoint_boundary_distances hf a b hc hq
  rw [hap, haq] at hu
  rw [hbp, hbq] at hz
  have htri := dist_triangle (a (v.1 + v.2)) w (b (v.1 + v.2))
  rw [hc _ hv.2.2] at htri
  have hwf : AtFraction (a (v.1+v.2)) (b (v.1+v.2)) (v.2/(v.1+v.2)) w := by
    have hu' : dist (a (v.1+v.2)) w ≤ c*v.2 := hu.trans_eq (by rw [v₂]; ring)
    have hz' : dist w (b (v.1+v.2)) ≤ c*v.1 := hz.trans_eq (by rw [v₁]; ring)
    have hmul := congrArg (c * ·) (sectorRatio_mul v hv.1 hv.2.1)
    constructor <;> rw [hc _ hv.2.2] <;> linarith only [hu', hz', htri, hmul]
  have hrat := sectorRatio_mem v hv.1 hv.2.1
  have hwH := hwf.dist_eq_zero_of_transport hT hrat.1 hrat.2
    (sectorPoint_radial_fraction hf a b v hv.1 hv.2.1)
  constructor
  · exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans hw.1
  · rw [dist_comm]
    exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans ((dist_comm _ _).trans hw.2)

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralSectorSeminorm
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X] {D : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → X}

private theorem eventually_interior_step {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ interior D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact hlim (isOpen_interior.mem_nhds hp)

private theorem seminorm_of_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D)
    (speed : (ℝ × ℝ) → ℝ)
    (hs : ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ), 0 < t → x + t • v ∈ D →
      dist (H x) (H (x + t • v)) = t * speed v) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), (P : (ℝ × ℝ) → ℝ) = speed := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hadd (v w : ℝ × ℝ) : speed (v + w) ≤ speed v + speed w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((eventually_interior_step hp v).and
      (eventually_interior_step hp (v + w)))).exists
    have hpath : p + t • v + t • w = p + t • (v + w) := by module
    have hw := hs (p + t • v) hv w t ht (hpath ▸ interior_subset hvw)
    rw [hpath] at hw
    have htri := dist_triangle (H p) (H (p + t • v)) (H (p + t • (v + w)))
    rw [hs p hp v t ht (interior_subset hv), hw,
      hs p hp (v + w) t ht (interior_subset hvw), ← mul_add] at htri
    exact (mul_le_mul_iff_right₀ ht).mp htri
  have hzero : speed 0 = 0 := by
    have hz := hs p hp 0 1 zero_lt_one (by simpa using interior_subset hp)
    simpa using hz.symm
  have hsmul (r : ℝ) (v : ℝ × ℝ) : speed (r • v) = ‖r‖ * speed v := by
    obtain ⟨t, ht, hv⟩ := (hpos.and (eventually_interior_step hp (r • v))).exists
    have hbase := hs p hp (r • v) t ht (interior_subset hv)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hend : p + t • (r • v) + (-(t * r)) • v = p := by module
      have he := hs (p + t • (r • v)) hv v (-(t * r)) (neg_pos.mpr (mul_neg_of_pos_of_neg ht hr))
        (by rw [hend]; exact interior_subset hp)
      rw [hend, dist_comm, hbase] at he
      rw [Real.norm_eq_abs, abs_of_neg hr]
      apply mul_left_cancel₀ ht.ne'
      linarith only [he]
    · simp [hzero]
    · have he := hs p hp v (t * r) (mul_pos ht hr) (by simpa [mul_smul] using interior_subset hv)
      rw [mul_smul, hbase, mul_assoc] at he
      rw [Real.norm_eq_abs, abs_of_pos hr]
      exact mul_left_cancel₀ ht.ne' he
  exact ⟨Seminorm.of speed hadd hsmul, rfl⟩

private theorem sector_distance_boundary (hD : Convex ℝ D)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) (P : Seminorm ℝ (ℝ × ℝ))
    (hi : ∀ x ∈ interior D, ∀ y ∈ D, dist (H x) (H y) = P (y - x))
    {x y : ℝ × ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dist (H x) (H y) = P (y - x) := by
  let f (t : ℝ) := dist (dist (H x) (H y)) ((1 - t) * P (y - x))
  let g (t : ℝ) := t * (dist (H x) (H p) + dist (H y) (H p))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    have htpos : 0 < t := ht
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
    let u := (1 - t) • x + t • p
    let v := (1 - t) • y + t • p
    have hu : u ∈ interior D := hD.combo_self_interior_mem_interior hx hp hs htpos (by ring)
    have hv : v ∈ interior D := hD.combo_self_interior_mem_interior hy hp hs htpos (by ring)
    have hd := hi u hu v (interior_subset hv)
    have hsub : v - u = (1 - t) • (y - x) := by dsimp [v, u]; module
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs] at hd
    have hxu : dist (H x) (H u) = t * dist (H x) (H p) :=
      (hH hx (interior_subset hp) htpos.le ht'.le).1
    have hyv : dist (H y) (H v) = t * dist (H y) (H p) :=
      (hH hy (interior_subset hp) htpos.le ht'.le).1
    simpa only [f, g, hd, hxu, hyv, mul_add] using dist_dist_dist_le (H x) (H y) (H u) (H v)
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have hcg : Continuous g := by dsimp [g]; fun_prop
  have h0 := le_of_tendsto_of_tendsto hcf.continuousWithinAt.tendsto hcg.continuousWithinAt.tendsto he
  exact dist_le_zero.mp (by simpa [f, g] using h0)

/-- The pullback distances of an affine geodesic parametrization on a convex
sector with nonempty interior are given by a single seminorm on the plane.
The conclusion includes pairs of boundary points. -/
theorem exists_sector_seminorm (hD : Convex ℝ D) (htr : FractionTransport X)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), ∀ x ∈ D, ∀ y ∈ D, dist (H x) (H y) = P (y - x) := by
  obtain ⟨speed, hs⟩ := exists_sector_speed hD htr hH hp
  obtain ⟨P, hP⟩ := seminorm_of_sector_speed hp speed hs
  have hi (x : ℝ × ℝ) (hx : x ∈ interior D) (y : ℝ × ℝ) (hy : y ∈ D) :
      dist (H x) (H y) = P (y - x) := by
    have hv := hs x hx (y - x) 1 zero_lt_one (by simpa using hy)
    simpa [← hP] using hv
  exact ⟨P, fun _ hx _ hy ↦ sector_distance_boundary hD hH hp P hi hx hy⟩

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireCompletion
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set
open scoped Topology

/-- Exact midpoints pass through a dense isometry into a complete space if
midpoints in the source satisfy the fractional transport inequality. -/
theorem midpoints_of_dense_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [CompleteSpace Y] (f : X → Y) (hf : Isometry f) (hd : DenseRange f)
    (hmid : ∀ a b : X, ∃ z, AtFraction a b (1 / 2) z) (hT : FractionTransport X) :
    ∀ a b : Y, ∃ z, AtFraction a b (1 / 2) z := by
  intro a b
  have approx (y : Y) : ∃ x : ℕ → X, Tendsto (fun n ↦ f (x n)) atTop (𝓝 y) := by
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose x hx using hw
    exact ⟨x, hlim.congr fun n ↦ (hx n).symm⟩
  obtain ⟨x, hx⟩ := approx a
  obtain ⟨y, hy⟩ := approx b
  choose mid hm using fun n ↦ hmid (x n) (y n)
  have hc : CauchySeq (fun n ↦ f (mid n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
    refine ⟨max M N, fun i hi j hj ↦ ?_⟩
    have h₁ := hM i ((le_max_left M N).trans hi) j ((le_max_left M N).trans hj)
    have h₂ := hN i ((le_max_right M N).trans hi) j ((le_max_right M N).trans hj)
    have h := hT (by norm_num) (by norm_num) (hm i) (hm j)
    simp only [hf.dist_eq] at h₁ h₂ ⊢
    linarith only [h₁, h₂, h]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, ?_, ?_⟩
  · apply tendsto_nhds_unique (hx.dist hz)
    exact ((hx.dist hy).const_mul (1 / 2 : ℝ)).congr fun n ↦ by
      simpa only [hf.dist_eq] using (hm n).1.symm
  · apply tendsto_nhds_unique (hz.dist hy)
    exact ((hx.dist hy).const_mul (1 - 1 / 2 : ℝ)).congr fun n ↦ by
      simpa only [hf.dist_eq] using (hm n).2.symm

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralRelabel
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v v' w

namespace WireTensor

variable {k : Type u} {J : Type v} {R : Type v'}

section
variable [CommSemiring k] [Fintype J] [Fintype R]

omit [Fintype R] in
private theorem relabelTensor_wire (e : J ≃ R) (a b : J) (I : Type w) [Fintype I] :
    Restricts (relabelTensor e (wire (k := k) (e a) (e b) I)) (wire a b I) ∧
    Restricts (wire (k := k) a b I) (relabelTensor e (wire (e a) (e b) I)) := by
  let q (j a : J) : (j = a → I) ≃ (e j = e a → I) :=
    { toFun := fun f h ↦ f (e.injective h)
      invFun := fun f h ↦ f (congrArg e h)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex (fun j ↦ (q j a).prodCongr (q j b))
  intro x
  let B (r : R) := (r = e a → I) × (r = e b → I)
  let y (j : J) : B (e j) := (q j a (x j).1, q j b (x j).2)
  classical
  change (if (x a).1 rfl = (x b).2 rfl then (1 : k) else 0) =
    if (Equiv.piCongrLeft B e y (e a)).1 rfl = (Equiv.piCongrLeft B e y (e b)).2 rfl then 1 else 0
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  rfl
end

namespace SpectralPoint
variable [Field k] [Fintype J] [Fintype R]

/-- Wire distances follow the party labels under a bijection. -/
theorem wireDistance_relabel (F : SpectralPoint k J) (e : R ≃ J) (a b : R) :
    (F.relabel e).wireDistance a b = F.wireDistance (e a) (e b) := by
  have h := relabelTensor_wire (k := k) e.symm (e a) (e b) (Fin 2)
  simp only [Equiv.symm_apply_apply] at h
  exact congrArg (fun v : NNReal ↦ Real.log v / Real.log 2) (F.value_eq_of_mutual h)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ConfigurationClosure
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open Filter Set
open scoped Topology

private theorem exists_party_pattern {ι J : Type*} [Fintype ι] (f : ι → J) :
    ∃ p : PartyPattern ι, ∃ e : (Fin p.1.val ⊕ ((Set.range f)ᶜ : Set J)) ≃ J,
      ∀ i, e (.inl (p.2.1 i)) = f i := by
  classical
  let used := Set.range f
  let : Fintype used := Fintype.ofFinite used
  let e := Fintype.equivFin used
  let g := e ∘ Set.rangeFactorization f
  have hg : Function.Surjective g := e.surjective.comp Set.rangeFactorization_surjective
  have hcard : Fintype.card used ≤ Fintype.card ι :=
    Fintype.card_le_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  refine ⟨⟨⟨Fintype.card used, by omega⟩, g, hg⟩,
    (Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.Set.sumCompl used), ?_⟩
  intro i
  simp [g, used]

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

private theorem normalize_realization {d : ι → ι → ℝ} (w : WireRealization k d)
    {a b : ι} (hab : d a b ≠ 0) :
    ∃ p : PartyPattern ι, SpectralPoint.Realizes k p.2.1 (fun i ↦ d i.1 i.2) := by
  classical
  obtain ⟨p, e, he⟩ := exists_party_pattern w.label
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  let : Fintype ((range w.label)ᶜ : Set w.Parties) := Fintype.ofFinite _
  let H := w.spectrum.relabel e
  have hwire (i j : ι) : H.wireDistance (.inl (p.2.1 i)) (.inl (p.2.1 j)) =
      w.spectrum.wireDistance (w.label i) (w.label j) := by
    rw [show H = w.spectrum.relabel e from rfl, w.spectrum.wireDistance_relabel, he, he]
  have hpos : 0 < H.subpartyExponent := by
    have hw : 0 < w.spectrum.wireDistance (w.label a) (w.label b) := by
      refine lt_of_le_of_ne (w.spectrum.wireDistance_nonneg _ _) ?_
      intro hz
      exact hab (by rw [w.distances, ← hz, mul_zero])
    rw [← hwire] at hw
    exact hw.trans_le (H.wireDistance_le_subpartyExponent _ _)
  refine ⟨p, H.subpartyNormalization hpos, w.scale * H.subpartyExponent,
    mul_pos w.scale_pos hpos, ?_⟩
  rintro ⟨i, j⟩
  dsimp only
  rw [H.subpartyNormalization_wireDistance hpos, hwire, w.distances]
  field_simp [hpos.ne']

omit [Fintype ι] in
/-- Lemma 2.3. A coordinatewise limit of realizable wire configurations on a
fixed finite label set is realizable at a common positive scale. -/
theorem RealizableUpToScale.limit [Finite ι] {d : ι → ι → ℝ} (seq : ℕ → ι → ι → ℝ)
    (hseq : ∀ m, RealizableUpToScale k (seq m))
    (hlim : ∀ i j, Tendsto (fun m ↦ seq m i j) atTop (𝓝 (d i j))) : RealizableUpToScale k d := by
  classical
  let := Fintype.ofFinite ι
  by_cases hzero : ∀ i j, d i j = 0
  · obtain ⟨w⟩ := hseq 0
    let center : w.Parties := Classical.ofNonempty
    exact ⟨{
      Parties := w.Parties
      spectrum := w.spectrum
      label := fun _ ↦ center
      scale := 1
      scale_pos := zero_lt_one
      distances := fun i j ↦ by rw [hzero, w.spectrum.wireDistance_self, mul_zero] }⟩
  obtain ⟨a, ha⟩ := not_forall.mp hzero
  obtain ⟨b, hab⟩ := not_forall.mp ha
  have : Nonempty ι := ⟨a⟩
  have hd : (fun i : ι × ι ↦ d i.1 i.2) ≠ 0 := fun h ↦ hab (congrFun h (a, b))
  have hpatterns : ∃ᶠ m in atTop, ∃ p : PartyPattern ι,
      SpectralPoint.Realizes k p.2.1 (fun i ↦ seq m i.1 i.2) := by
    apply ((hlim a b).eventually_ne hab).frequently.mono
    intro m hm
    obtain ⟨w⟩ := hseq m
    exact normalize_realization w hm
  obtain ⟨p, G, t, ht, heq⟩ := SpectralPoint.realizes_limit_of_finite_patterns
    (fun p : PartyPattern ι ↦ Fin p.1.val) (fun p ↦ p.2.1) (fun p ↦ p.2.2)
    hd (fun m i ↦ seq m i.1 i.2) hpatterns (fun i ↦ hlim i.1 i.2)
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  have : Nontrivial (Fin p.1.val) := G.nontrivial_parties
  exact ⟨{
    Parties := Fin p.1.val
    spectrum := G
    label := p.2.1
    scale := t
    scale_pos := ht
    distances := fun i j ↦ (heq (i, j)).symm }⟩

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ConfigurationCompletion
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RealizableUpToScale

open Filter Set
open scoped Topology

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- The coordinatewise closed set of realizable distance matrices on a
fixed finite label set. -/
theorem isClosed : IsClosed {d : ι → ι → ℝ | RealizableUpToScale k d} :=
  IsSeqClosed.isClosed fun x _ hx hlim ↦ RealizableUpToScale.limit x hx
    fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j

/-- Realizability of every finite configuration passes from a pseudometric
space to its metric completion. -/
theorem completion {X : Type*} [PseudoMetricSpace X]
    (hX : ∀ y : ι → X, RealizableUpToScale k (fun i j ↦ dist (y i) (y j)))
    (z : ι → UniformSpace.Completion X) :
    RealizableUpToScale k (fun i j ↦ dist (z i) (z j)) := by
  let D (w : ι → UniformSpace.Completion X) := fun i j ↦ dist (w i) (w j)
  have hc : Continuous D := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).dist (continuous_apply j)
  let embed (y : ι → X) : ι → UniformSpace.Completion X := fun i ↦ ↑(y i)
  have hdense : DenseRange embed :=
    DenseRange.piMap (fun _ : ι ↦ UniformSpace.Completion.denseRange_coe (α := X))
  refine hdense.induction_on (p := fun w ↦ RealizableUpToScale k (D w)) z
    (isClosed.preimage hc) ?_
  intro y
  simpa only [D, embed, UniformSpace.Completion.dist_eq] using hX y

end WireTensor.RealizableUpToScale

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StateCount
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  fermionIntegral_pos partitionDimension_zero partition_cumulative_log_tendsto cumulativeWeight)

theorem stateExponent_pos : 0 < stateExponent :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (half_pos fermionIntegral_pos)))
    (Real.log_pos (by norm_num))

theorem cutoffCount_pos (H : ℕ) : 0 < cutoffCount H := by
  have h := Finset.single_le_sum (s := Finset.range (H+1)) (f := partitionDimension)
    (fun _ _ => Nat.zero_le _) (a := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ H))
  exact (Nat.zero_lt_one.trans_le (by simpa only [partitionDimension_zero, cutoffCount] using h))

/-- The partition-function asymptotic in the logarithmic base and energy units
of the two shifted flattening bounds. -/
theorem cutoffCount_limit :
    Tendsto (fun k : ℕ => Real.logb 2 (cutoffCount k) / Real.sqrt k)
      atTop (𝓝 stateExponent) := by
  have h := partition_cumulative_log_tendsto.div_const (Real.log 2)
  apply h.congr fun k => ?_
  simp only [cumulativeWeight, Real.logb, cutoffCount, Nat.cast_sum]
  ring

private theorem card_partitionCutoff (k : ℕ) :
    (partitionCutoff k).card = cutoffCount k := by
  apply Finset.card_biUnion
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro s hsa hsb
  exact hab ((mem_partitionSlice.mp hsa).symm.trans (mem_partitionSlice.mp hsb))

/-- The dimension bound for finite occupation states of doubled energy at most `k`. -/
theorem occupationCount_le (N k : ℕ) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ≤
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (forgetModeBound N k).injective

/-- Once modes below `k` are included, the entire partition cutoff occurs. -/
theorem occupationCount_eq (N k : ℕ) (hk : k ≤ N) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} =
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  apply Fintype.card_of_bijective (f := forgetModeBound N k)
  refine ⟨(forgetModeBound N k).injective, ?_⟩
  intro s
  have hs := mem_partitionCutoff.mp s.property
  have hb (i : ℕ) (hi : i ∈ s.val) : i < N := by
    have hi' := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun j _ => Nat.zero_le _) hi
    change 2*i+1 ≤ Lemmata.FockCircuits.doubledEnergy s.val at hi'
    omega
  refine ⟨⟨s.val.attachFin hb, ?_⟩, ?_⟩
  · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
    exact_mod_cast hs
  · exact Subtype.ext (Finset.map_valEmbedding_attachFin hb)

/-- A negative doubled-energy cutoff contains no states, including the vacuum. -/
theorem occupationCount_of_neg (N : ℕ) {B : ℤ} (hB : B < 0) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ B} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun s => ?_⟩
  have h := s.property
  rw [← doubledEnergy_map_val] at h
  omega

theorem tendsto_roundedQuadratic (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (roundedQuadratic a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hlower : Tendsto (fun n : ℕ ↦ a - 1 / (n : ℝ) ^ 2) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    change a - 1 / (n : ℝ) ^ 2 ≤ (⌊(n : ℝ) ^ 2 * a⌋ : ℝ) / (n : ℝ) ^ 2
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [Int.lt_floor_add_one ((n : ℝ) ^ 2 * a)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    exact (div_le_iff₀ hn').2 (mul_comm a ((n : ℝ) ^ 2) ▸ Int.floor_le _)

private theorem tendsto_quadraticScale_toNat {g : ℕ → ℤ} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto (fun n : ℕ ↦ (g n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ ((g n).toNat : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  apply hg.congr'
  filter_upwards [hg.eventually_const_lt ha] with n hn
  have hnonneg : (0 : ℝ) ≤ g n := by
    by_contra! hneg
    exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
  have hcast := Int.toNat_of_nonneg (show 0 ≤ g n by exact_mod_cast hnonneg)
  have heq : ((g n).toNat : ℝ) = g n := by exact_mod_cast hcast
  exact congrArg (fun x : ℝ ↦ x / (n : ℝ) ^ 2) heq.symm

theorem tendsto_quadraticEnergy {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (quadraticEnergy a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) :=
  tendsto_quadraticScale_toNat ha (tendsto_roundedQuadratic a)

theorem tendsto_shiftedEnergy {v w δ : ℝ} (hv : 0 < v) (hw : 0 < w) (positive : Bool)
    (h : 0 < (if positive then v + w + 2 * δ else v + w - 2 * δ)) :
    Tendsto (fun n : ℕ ↦ (shiftedEnergy v w δ positive n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (if positive then v + w + 2 * δ else v + w - 2 * δ)) := by
  have hbase := (tendsto_quadraticEnergy hv).add (tendsto_quadraticEnergy hw)
  have hdisp := (tendsto_roundedQuadratic δ).const_mul 2
  unfold shiftedEnergy
  apply tendsto_quadraticScale_toNat h
  cases positive
  · simpa only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, sub_div, add_div, mul_div_assoc] using hbase.sub hdisp
  · simpa only [↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      add_div, mul_div_assoc] using hbase.add hdisp

/-- The logarithmic state-count asymptotic along an integral cutoff growing as
`v * n²`. The growth constant is expressed in base two. -/
theorem count_quadratic_limit (D H : ℕ → ℕ) {c v : ℝ} (hv : 0 < v)
    (hD : Tendsto (fun k : ℕ => Real.logb 2 (D k) / Real.sqrt k) atTop (𝓝 c))
    (hH : Tendsto (fun n : ℕ => (H n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => Real.logb 2 (D (H n)) / n) atTop (𝓝 (c * Real.sqrt v)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn
  have hHreal := hH.pos_mul_atTop hv hn2
  have hHtop : Tendsto H atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hHreal.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [hn']
  have hs : Tendsto (fun n : ℕ => Real.sqrt (H n) / n) atTop (𝓝 (Real.sqrt v)) := by
    refine hH.sqrt.congr fun n => ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ((hD.comp hHtop).mul hs).congr' ?_
  filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
  have hp : Real.sqrt (H n) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  change Real.logb 2 (D (H n)) / Real.sqrt (H n) * (Real.sqrt (H n) / n) =
    Real.logb 2 (D (H n)) / n
  field_simp [hp]

/-- A fixed power of the quadratic energy cutoff has subexponential size. -/
theorem logb_polynomial_overhead (h : ℕ → ℕ) (v : ℝ) (d : ℕ)
    (hh : Tendsto (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (((h n + 1)^d : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : Tendsto (fun n : ℕ ↦ ((d : ℝ) * 3) * (Real.logb 2 n / n)) atTop (𝓝 0) := by
    simpa using hlog.const_mul ((d : ℝ) * 3)
  apply squeeze_zero' _ _ upper
  · filter_upwards with n
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  · filter_upwards [hh.eventually (gt_mem_nhds (show v < v + 1 by linarith)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (v+2),
      eventually_ge_atTop (1 : ℕ)] with n hn hv hn1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnpos : 0 < (n : ℝ) := by linarith
    have hh' : (h n : ℝ) < (v + 1) * (n : ℝ)^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hnpos)).mp hn
    have bound : (h n : ℝ) + 1 ≤ (n : ℝ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (n : ℝ)),
        sq_nonneg ((n : ℝ)-1)]
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_pow]
    calc
      _ ≤ (d : ℝ) * Real.logb 2 ((n : ℝ)^3) / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) bound) (by positivity))
          (by positivity)
      _ = _ := by rw [Real.logb_pow]; push_cast; ring

/-- Removing the empty state preserves any positive exponential growth rate. -/
theorem logb_pred_rate (D : ℕ → ℕ) (t : ℝ) (ht : 0 < t)
    (hD : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((D n - 1 : ℕ) : ℝ) / n) atTop (𝓝 t) := by
  have hlarge : ∀ᶠ n in atTop, 2 ≤ D n := by
    filter_upwards [hD.eventually (lt_mem_nhds ht)] with n hn
    by_contra! h
    have heq : D n = 0 ∨ D n = 1 := by omega
    rcases heq with h0 | h1 <;> simp_all
  have hlower : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n - 1 / n) atTop (𝓝 t) := by
    simpa using hD.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hD
  · filter_upwards [hlarge] with n hn
    have h1 : 0 < ((D n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D n - 1 by omega)
    have h2 : (D n : ℝ) ≤ ((D n - 1 : ℕ) : ℝ) * 2 := by
      exact_mod_cast (show D n ≤ (D n - 1) * 2 by omega)
    have H := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (show 0 < D n by omega)) h2
    rw [Real.logb_mul h1.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at H
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [hlarge] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (show 0 < D n - 1 by omega)) (by exact_mod_cast Nat.sub_le (D n) 1)

theorem crossingEnergy_count_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy t n)) / n)
      atTop (𝓝 t) := by
  have hp := div_pos ht stateExponent_pos
  have h := count_quadratic_limit cutoffCount (crossingEnergy t) (sq_pos_of_pos hp)
    cutoffCount_limit (tendsto_quadraticEnergy (sq_pos_of_pos hp))
  rwa [Real.sqrt_sq hp.le, mul_div_cancel₀ _ stateExponent_pos.ne'] at h

/-- The exponential rates in Theorem 3.1, using one integral displacement for both
bounds. The first dimension omits the empty state and the second includes it. -/
theorem shiftedCrossing_rates (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((cutoffCount (crossingEnergy t n) - 1 : ℕ) : ℝ) / n)
      atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy u n)) / n)
      atTop (𝓝 u) ∧
    ∀ positive : Bool,
      Tendsto (fun n : ℕ => Real.logb 2 (crossingFactorBound t u δ positive n) / n) atTop
        (𝓝 (Real.sqrt (if positive then t^2+u^2+δ else t^2+u^2-δ))) := by
  refine ⟨logb_pred_rate _ t ht (crossingEnergy_count_limit t ht),
    crossingEnergy_count_limit u hu, ?_⟩
  intro positive
  let v := (t / stateExponent)^2
  let w := (u / stateExponent)^2
  let d := δ / (2 * stateExponent^2)
  let T := if positive then t^2+u^2+δ else t^2+u^2-δ
  have hc := stateExponent_pos
  have hv : 0 < v := sq_pos_of_pos (div_pos ht hc)
  have hw : 0 < w := sq_pos_of_pos (div_pos hu hc)
  have hT : 0 < T := by cases positive <;> dsimp [T] <;> linarith
  have hscale : (if positive then v + w + 2*d else v + w - 2*d) = T / stateExponent^2 := by
    cases positive <;> dsimp [v, w, d, T] <;> field_simp
  have hpos : 0 < (if positive then v + w + 2*d else v + w - 2*d) :=
    hscale ▸ div_pos hT (sq_pos_of_pos hc)
  have hcount := count_quadratic_limit cutoffCount (shiftedEnergy v w d positive)
    hpos cutoffCount_limit (tendsto_shiftedEnergy hv hw positive hpos)
  rw [hscale, Real.sqrt_div hT.le, Real.sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne'] at hcount
  have hpoly := logb_polynomial_overhead (crossingEnergy t) v 4 (tendsto_quadraticEnergy hv)
  have htotal := hpoly.add hcount
  rw [zero_add] at htotal
  apply htotal.congr fun n => ?_
  change Real.logb 2 (((crossingEnergy t n + 1)^4 : ℕ) : ℝ) / n +
    Real.logb 2 (cutoffCount (shiftedEnergy v w d positive n)) / n =
    Real.logb 2 ((((crossingEnergy t n + 1)^4 : ℕ) *
      cutoffCount (shiftedEnergy v w d positive n) : ℕ) : ℝ) / n
  have hn : 0 < (cutoffCount (shiftedEnergy v w d positive n) : ℝ) := by
    exact_mod_cast cutoffCount_pos _
  rw [Nat.cast_mul, Real.logb_mul (by positivity) hn.ne', add_div]

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CrossingCard
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

/-- The positive particle-number sectors together index exactly the cutoff count
minus the unique empty occupation state. This includes the zero-energy cutoff. -/
theorem crossingState_card (H : ℕ) :
    Fintype.card (Σ m : Fin H, EnergySector H (m.val + 1) H) = cutoffCount H - 1 := by
  classical
  have h := Fintype.card_congr ((Equiv.optionCongr
    ((boundedStateEquivSectors H).symm.trans (nonvacuumEquiv H).symm)).trans
    (Equiv.optionSubtypeNe (emptyOccupation H)))
  rw [Fintype.card_option, occupationCount_eq H H le_rfl] at h
  omega

open Lemmata.FockCircuits.FiniteIdentity (Index)

private theorem modeCutoff_card (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (indexEnergy (N := N)) B) =
      Fintype.card (Cutoff (doubledEnergy (N := N)) B) := by
  symm
  let toIndex (s : Cutoff (doubledEnergy (N := N)) B) : Cutoff (indexEnergy (N := N)) B :=
    ⟨⟨s.1.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr j.isLt)⟩, (doubledEnergy_map_val s.1).le.trans s.2⟩
  apply Fintype.card_of_bijective (f := toIndex)
  constructor
  · intro s t h
    exact Subtype.ext <| Finset.map_injective Fin.valEmbedding <| congrArg (fun p => p.val.val) h
  · intro p
    have h (i : ℕ) (hi : i ∈ p.val.val) : i < N :=
      Finset.mem_range.mp (Finset.mem_powerset.mp p.val.property hi)
    refine ⟨⟨p.val.val.attachFin h, ?_⟩, Subtype.ext <| Subtype.ext ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact p.property
    · exact Finset.map_valEmbedding_attachFin h

/-- Upper bound for the number of finite-mode matrix indices below an integer cutoff. -/
theorem modeCutoff_card_le (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) B) ≤
      cutoffCount B.toNat := by
  rw [modeCutoff_card]
  by_cases h : 0 ≤ B
  · simpa only [Int.toNat_of_nonneg h] using occupationCount_le N B.toNat
  · rw [occupationCount_of_neg N (lt_of_not_ge h)]
    exact Nat.zero_le _

/-- A finite-mode matrix with at least `E` modes realizes every state at energy at most `E`. -/
theorem modeCutoff_card_eq (N E : ℕ) (h : E ≤ N) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) E) =
      cutoffCount E :=
  (modeCutoff_card N E).trans (occupationCount_eq N E h)

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifSupplyEnergy
section

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector.Supply

end MotifSelector.Supply

namespace WireTensor

variable {k J : Type*} [Fintype J] [Nonempty J]

/-- A connected network of equality wires realizes the diagonal by selecting
the output color on every incident half-wire. -/
theorem connectedNetwork_restricts_diagonal [CommSemiring k] {E I : Type*}
    [Fintype E] [Fintype I] (a b : E → J)
    (hconn : ∀ x : J → I, (∀ e, x (a e) = x (b e)) → ∀ i j, x i = x j) :
    Restricts (wireNetwork (k := k) a b (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) a b (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal, Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    let j : J := Classical.ofNonempty
    exact ⟨x j, fun i ↦ hconn x h i j⟩
  · rintro ⟨c, hc⟩ e
    exact (hc (a e)).trans (hc (b e)).symm

namespace SpectralPoint

variable [Field k] {E : Type} [Fintype E] (F : SpectralPoint k J) (a b : E → J)
variable (hconn : ∀ x : J → Fin 2, (∀ e, x (a e) = x (b e)) → ∀ i j, x i = x j)
include hconn

/-- The binary supply network has value at least two, giving a logarithmic
lower bound on the sum of the edge distances. -/
theorem one_le_sum_connected_wireDistance : 1 ≤ ∑ e, F.wireDistance (a e) (b e) := by
  have h := F.monotone (connectedNetwork_restricts_diagonal (k := k) a b hconn)
  rw [F.value_diagonal_fin] at h
  have hreal : (2 : ℝ) ≤ F.value (wireNetwork a b (fun _ ↦ Fin 2)) := by exact_mod_cast h
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hreal
  have hsum := F.log2_value_binary_wireNetwork a b (fun _ ↦ 1)
  simpa only [pow_one, Nat.cast_one, one_mul] using
    ((one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hlog).trans_eq hsum

/-- Some supply edge has positive spectral distance. -/
theorem exists_pos_connected_wireDistance : ∃ e, 0 < F.wireDistance (a e) (b e) := by
  by_contra! h
  have hnonpos := Finset.sum_nonpos (s := Finset.univ) (fun e _ ↦ h e)
  linarith [F.one_le_sum_connected_wireDistance a b hconn]

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifWidths
section

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifWidths

open MotifGrid

private theorem selectorBits_le (K n h : ℕ) :
    selectorBits K n h ≤ Nat.clog 2 K + h * Nat.clog 2 n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add, Nat.mul_comm h, pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

/-- Arbitrarily small selector fraction, with an arbitrary dependence of the
number `K t` of direct-sum copies on the denominator multiple `t`. -/
theorem exists_selector_block (den n : ℕ) (hd : 0 < den) (K : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t h : ℕ, 0 < t ∧ 0 < h ∧
      (selectorBits (K t) n h : ℝ) / (h * (t * den) : ℝ) < δ := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * (Nat.clog 2 n : ℝ) / δ)
  have ht0 : 0 < t := Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 n : ℝ) / δ).trans_lt ht)
  obtain ⟨h, hh⟩ := exists_nat_gt (2 * (Nat.clog 2 (K t) : ℝ) / δ)
  have hh0 : 0 < h :=
    Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 (K t) : ℝ) / δ).trans_lt hh)
  let B : ℝ := t * den
  have htB : (t : ℝ) ≤ B := by
    change (t : ℝ) ≤ t * den
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have hB1 : 1 ≤ B := (show (1 : ℝ) ≤ t by exact_mod_cast ht0).trans htB
  have hn : 2 * (Nat.clog 2 n : ℝ) < B * δ :=
    ((div_lt_iff₀ hδ).mp ht).trans_le (mul_le_mul_of_nonneg_right htB hδ.le)
  have hK := (div_lt_iff₀ hδ).mp hh
  have hs : (selectorBits (K t) n h : ℝ) ≤ (Nat.clog 2 (K t) : ℝ) + h * (Nat.clog 2 n : ℝ) :=
    by exact_mod_cast selectorBits_le (K t) n h
  have hhB : 0 < (h : ℝ) * B := mul_pos (Nat.cast_pos.mpr hh0) (zero_lt_one.trans_le hB1)
  refine ⟨t, h, ht0, hh0, (div_lt_iff₀ hhB).mpr ?_⟩
  have hK' := hK.trans_le (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg h) hδ.le) hB1)
  nlinarith only [hs, hK', mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hh0)]

variable {I : Type*} [Fintype I]

variable {D S : Type*} [Fintype D] [Fintype S]
variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

end MotifWidths

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedResidue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open LaurentPolynomial

/-- Multiplication by the Laurent binomial gives the difference of consecutive
coefficients of the same parity. -/
theorem coeff_T_two_sub_one_mul {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (j : ℤ) :
    ((T 2 - 1) * f).coeff j = f.coeff (j - 2) - f.coeff j := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- If the Laurent binomial clears the coefficients in a symmetric window, all
even coefficients of the original polynomial in that window equal its constant term. -/
theorem even_coeff_eq_zero_coeff {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (B : ℤ)
    (h : ∀ j : ℤ, |j| ≤ B → ((T 2 - 1) * f).coeff j = 0)
    (k : ℤ) (hk : |2 * k| ≤ B) :
    f.coeff (2 * k) = f.coeff 0 := by
  have step (j : ℤ) (hj : -B ≤ j ∧ j ≤ B) : f.coeff (j - 2) = f.coeff j := by
    exact sub_eq_zero.mp ((coeff_T_two_sub_one_mul f j).symm.trans (h j (abs_le.mpr hj)))
  rw [abs_le] at hk
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← step _ hk]
    have he : 2 * ((n : ℤ) + 1) - 2 = 2 * (n : ℤ) := by omega
    rw [he]
    exact ih (by omega)
  | pred n ih =>
    have hs := step (2 * -(n : ℤ)) (by omega)
    have he : 2 * (-(n : ℤ) - 1) = 2 * -(n : ℤ) - 2 := by omega
    rw [he, hs]
    exact ih (by omega)

end Crossing

set_option autoImplicit false

open scoped BigOperators
namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable (R : Type*) [CommRing R]

private theorem coeff_mul_shift (p : LaurentPolynomial R) (k : ℤ) :
    (p * LaurentPolynomial.T (-k)).coeff 0 = p.coeff k := by
  change (p * AddMonoidAlgebra.single (-k) (1 : R)).coeff 0 = p.coeff k
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, zero_add, mul_one]

private theorem coeff_weighted_scalar (c : R) (s p v : LaurentPolynomial R) (k : ℤ) :
    (s * (LaurentPolynomial.C c * p) * v).coeff k = c * (s * p * v).coeff k := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem shifted_replacements (L e K W w d : ℕ) (k : ℤ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + K + W ≤ 2 * L) (hk : -(K : ℤ) ≤ k ∧ k ≤ K)
    (v : LaurentPolynomial R)
    (hu : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hl : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff k) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff k) := by
  have htu : UpperBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using upperBound_monomial R 1 (-k) (-k) le_rfl
  have htl : LowerBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using lowerBound_monomial R 1 (-k) (-k) le_rfl
  have hu' := upperBound_mono R (upperBound_mul R hu htu)
    (show (e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k ≤
      (↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) by omega)
  have hl' := lowerBound_mono R (lowerBound_mul R hl htl)
    (show -(↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) ≤
      -(e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k by omega)
  obtain ⟨hf, hr⟩ := cutoff_partial_replacements R L (e + K) W w d P hpole
    hdegree hleft hright hw hcut (v * LaurentPolynomial.T (-k)) hu' hl'
  rw [← mul_assoc _ v _, coeff_mul_shift, ← mul_assoc _ v _, coeff_mul_shift] at hf hr
  exact ⟨hf, hr⟩

private theorem forward_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I = Lemmata.FockCircuits.doubledEnergy J)
    (hcut : Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (forward_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (forward_partial_pole ht hempty d hdegree)
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, forward_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, forward_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).1

private theorem reverse_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I = Lemmata.FockCircuits.doubledEnergy J)
    (hcut : Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (reverse_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (reverse_partial_pole ht hempty d hdegree)
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, reverse_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, reverse_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).2

/-- Extracting a Laurent coefficient commutes with the sum over Wick matchings. -/
private theorem wickCoeff_list_sum (P : List (LaurentPolynomial R)) (k : ℤ) :
    P.sum.coeff k = (P.map fun p => p.coeff k).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, List.map_cons]

private theorem productPolynomial_coeff_of_terms (L d : ℕ) (A B : List SourceIndex)
    (I J : Finset ℕ) (k : ℤ)
    (h : ∀ t ∈ Matching.terms A B,
      (actualTerm R L d t I J).coeff k = (commonTerm R L d t I J).coeff k) :
    (productPolynomial R L d A B I J).coeff k =
      (((Matching.terms A B).map fun t => commonTerm R L d t I J).sum).coeff k := by
  rw [productPolynomial_eq_sum, wickCoeff_list_sum, wickCoeff_list_sum]
  simp only [List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left h)

/-- When the multiplier cancels every pole at a specified coefficient, the signed
commutator vanishes at that coefficient. The two products use opposite normal orders. -/
theorem weighted_matrix_locality_of_terms (L d : ℕ) (A B I J : Index L) (k : ℤ)
    (hforward : ∀ t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k)
    (hreverse : ∀ t ∈ Matching.terms (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff k -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff k = 0 := by
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  have h : (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
      I.val J.val).coeff k = u • (productPolynomial R L d (B.val.sort.map Sum.inr)
      (A.val.sort.map Sum.inl) I.val J.val).coeff k := by
    rw [productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hforward,
      productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hreverse]
    simpa only [u, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff k)
        (common_sum_exchange R L d A.val.sort B.val.sort I.val J.val)
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) :=
    by simp
  rw [hC] at h
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add] at h
  let e : R := (dualSign J.val : R)
  have hs : e * e = 1 := by
    simpa only [e, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff k
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff k
  change e * a = u • (e * b) at h
  change a - u • b = 0
  apply sub_eq_zero.mpr
  calc
    a = e * (e * a) := by rw [← mul_assoc, hs, one_mul]
    _ = e * (u • (e * b)) := by rw [h]
    _ = u • b := by
      simp only [Units.smul_def, zsmul_eq_mul]
      calc
        _ = (u : ℤ) * ((e * e) * b) := by ring
        _ = _ := by rw [hs, one_mul]

/-- The residue of the two ordered fermion fields at every even Laurent exponent in
the cutoff window. Exponent `2 * j` corresponds to the bivariate coefficient with
paper shift `s = -j-1`. -/
theorem shifted_weighted_matrix_residue (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : Lemmata.FockCircuits.doubledEnergy I.val + K + sourceEnergy B.val.sort + 2 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let x := (scaledMatrix R L A * constantMatrix R L B) I J
  let y := (constantMatrix R L B * scaledMatrix R L A) I J
  let u : ℤˣ := (-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)
  let t := LaurentPolynomial.T (R := R) 2 - 1
  let f (a : ℕ) := t ^ a * x - LaurentPolynomial.C ((u : ℤ) : R) * (t ^ a * y)
  have hcoeff (a : ℕ) (k : ℤ) :
      (f a).coeff k = (t ^ a * x).coeff k - u • (t ^ a * y).coeff k := by
    simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, Units.smul_def, zsmul_eq_mul]
  have hmul : t * f d = f (d + 1) := by
    dsimp only [f]
    rw [pow_succ]
    ring
  have hlocal (k : ℤ) (hk : |k| ≤ K) : (t * f d).coeff k = 0 := by
    rw [hmul, hcoeff]
    apply weighted_matrix_locality_of_terms R L (d + 1) A B I J k
    · intro m hm
      exact forward_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
    · intro m hm
      exact reverse_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
  have he := VPVNP.Crossing.even_coeff_eq_zero_coeff (f d) (K : ℤ) hlocal j hj
  rw [hcoeff, hcoeff] at he
  exact he.trans (weighted_matrix_residue R L A B I J d hdegree hw hIJ (by omega))

end Crossing

open Lemmata.FockCircuits
open Lemmata.FockCircuits.FiniteIdentity
namespace Crossing

private lemma map_terms {α β : Type*} (f : α → β) (A B : List α) :
    (Matching.terms A B).map (mapTerm f) = Matching.terms (A.map f) (B.map f) := by
  induction A generalizing B with
  | nil => simp [Matching.terms, mapTerm]
  | cons a A ih =>
    simp only [List.map_cons, Matching.terms, List.map_append, List.map_map,
      List.map_flatten, List.map_ofFn]
    congr 1
    · rw [← ih]
      simp only [List.map_map]
      rfl
    · apply congrArg List.flatten
      rw [List.ofFn_congr (List.length_map (f := f) (as := B)).symm]
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_def, Fin.val_cast, List.map_map, List.eraseIdx_map,
        ← ih, Fin.getElem_fin, List.getElem_map, List.length_map]
      rfl

private theorem reverseFullSum_eq_swapped (R : Type*) [CommRing R] (A B : List ℕ) :
    reverseFullSum R A B =
      fullMatchingSum R
        (Matching.crossGamma R fun m n => (Fock.contractionCoefficient m n : R))
        (Matching.terms (B.map Sum.inl) (A.map Sum.inr)) := by
  let flip : SourceIndex → SourceIndex := Sum.elim Sum.inr Sum.inl
  have h := map_terms flip (B.map Sum.inr) (A.map Sum.inl)
  have hB : (B.map Sum.inr).map flip = B.map Sum.inl := by simp [flip, List.map_map]
  have hA : (A.map Sum.inl).map flip = A.map Sum.inr := by simp [flip, List.map_map]
  rw [hB, hA] at h
  rw [reverseFullSum, ← h, fullMatchingSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, mapTerm, List.map_eq_nil_iff]
  split_ifs
  · unfold Matching.coefficient
    congr 1
    unfold orientedPairs
    simp only [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    obtain ⟨hl, hr⟩ := Matching.pair_mem_sources ht hp
    obtain ⟨n, _, hn⟩ := List.mem_map.mp hl
    obtain ⟨m, _, hm⟩ := List.mem_map.mp hr
    have he : p = (Sum.inr n, Sum.inl m) := Prod.ext hn.symm hm.symm
    rw [he]
    rfl
  · rfl

/-- Transposing the two operator-source labels gives the sign from reflecting
the variable difference and exchanging the two fermionic blocks. -/
theorem matrix_vacuum_exchange (R : Type*) [CommRing R] (L : ℕ) (A B : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((-1 : R) ^ (d + 1) * matrix R L (Pi.single B 1) ⟨∅, by simp⟩ A) := by
  rw [matrix_single_vacuum_eq_fullMatchingSum, matrix_single_vacuum_eq_fullMatchingSum,
    fullMatchingSum_exchange R _ _ d hd, reverse_fullMatchingSum R _ _ d hd,
    reverseFullSum_eq_swapped]

end Crossing

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

section
open LaurentPolynomial

/-- Inverting the Laurent variable reflects the pole-clearing multiplier. -/
private theorem invert_multiplier (d : ℕ) :
    invert ((T (R := R) 2 - 1) ^ d) = (-1) ^ d * T (-(2 * (d : ℤ))) * (T 2 - 1) ^ d := by
  have ht : T (R := R) (-2) * T 2 = 1 := by rw [← T_add]; norm_num
  have h : T (R := R) (-2) - 1 = -1 * T (-2) * (T 2 - 1) := by
    rw [neg_one_mul, neg_mul, mul_sub, mul_one, ht]
    ring
  simp only [map_pow, map_sub, invert_T, map_one]
  rw [h, mul_pow, mul_pow, T_pow]
  congr 2
  ring_nf

private theorem shift_coeff (f : LaurentPolynomial R) (n j : ℤ) :
    (T n * f).coeff j = f.coeff (j - n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply]
  simp [sub_eq_add_neg, add_comm]

/-- For equal external energy, the Laurent powers of the two fields in a matrix-product
entry add to minus the sum of the two source energies. Swapping the source whose Laurent
variable is recorded reflects the index about `-1`. -/
private theorem reflected_term (w W x y : ℤ) (d : ℕ) (s : ℤ) (v : R)
    (hd : 2 * (d : ℤ) + 2 = w + W) (hxy : x + y = -(w + W)) :
    ((T (R := R) 2 - 1) ^ d * (C v * T x)).coeff (2*s) =
      (-1) ^ d * ((T (R := R) 2 - 1) ^ d * (C v * T y)).coeff (-2*s-2) := by
  have h := invert_multiplier (R := R) d
  have ht : T (R := R) (-(2*(d:ℤ))) * T (-y) = T 2 * T x := by
    rw [← T_add, ← T_add]
    congr 1
    omega
  have he : invert ((T (R := R) 2 - 1) ^ d * (C v * T y)) =
      C ((-1 : R) ^ d) * (T 2 * ((T 2 - 1) ^ d * (C v * T x))) := by
    simp only [map_mul, h, invert_C, invert_T]
    rw [map_pow, map_neg, map_one]
    calc
      _ = (-1) ^ d * ((T (R := R) 2 - 1) ^ d * C v) *
          (T (-(2*(d:ℤ))) * T (-y)) := by ring
      _ = _ := by rw [ht]; ring
  have hec := congrArg (fun f : LaurentPolynomial R => f.coeff (2*s+2)) he
  simp only [invert_apply, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add, shift_coeff] at hec
  rw [show -(2 * s + 2) = -2*s - 2 by ring, add_sub_cancel_right] at hec
  simp only [LaurentPolynomial.single_eq_C] at hec
  have hs : (-1 : R) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  rw [hec, ← mul_assoc ((-1 : R) ^ d), hs, one_mul]

end
private theorem reflect_mode_mul_constant (c c' : R) (e : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) e) * LaurentPolynomial.C c' =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul]
  ring

private theorem reflect_constant_mul_mode (c c' : R) (e : ℤ) :
    LaurentPolynomial.C c * (LaurentPolynomial.C c' * LaurentPolynomial.T (R := R) e) =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul, mul_assoc]

/-- Switching the field that carries the Laurent variable reflects the selected
coefficient and interchanges the two ordered products. -/
private theorem forward_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = Lemmata.FockCircuits.doubledEnergy A.val + Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (Lemmata.FockCircuits.doubledEnergy A.val) (Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

private theorem reverse_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = Lemmata.FockCircuits.doubledEnergy A.val + Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (Lemmata.FockCircuits.doubledEnergy A.val) (Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

/-- The Laurent coefficient of the signed commutator at `2j` in orientation `(A,B)`
is the coefficient at `2(-j - 1)` in the opposite orientation, up to the explicit sign. -/
theorem commutator_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      -(((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) • ((-1 : R) ^ d)) *
      (((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (2 * (-j - 1)) -
        ((-1 : ℤˣ) ^ (B.val.sort.length * A.val.sort.length)) •
          ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (2 * (-j - 1))) := by
  rw [sourceEnergy_sort, sourceEnergy_sort] at hd
  rw [forward_matrix_reflect R L d A B I J j hd hIJ, reverse_matrix_reflect R L d A B I J j hd hIJ,
    show 2 * (-j - 1) = -2 * j - 2 by ring, Nat.mul_comm (B.val.sort (· ≤ ·)).length (A.val.sort (· ≤ ·)).length]
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) = a
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) = b
  generalize (A.val.sort (· ≤ ·)).length * (B.val.sort (· ≤ ·)).length = n
  have hs : (-1 : R)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : R) ^ d * b * (Eq.symm hs)

/-- The shifted coefficient identity in both orientations of the input blocks. A single
cutoff suffices for exponent `2 * j` and its reflected exponent `2 * (-j - 1)`. -/
theorem shifted_weighted_matrix_residue_all (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : Lemmata.FockCircuits.doubledEnergy I.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  by_cases h : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort
  · exact shifted_weighted_matrix_residue R L K A B I J d hd h hIJ (by omega) j hj
  rw [commutator_reflect R L d A B I J j hd hIJ]
  have hba : 2 * d + 2 = sourceEnergy B.val.sort + sourceEnergy A.val.sort := by omega
  have hj' : |2 * (-j - 1)| ≤ (K+2 : ℕ) := by
    have := abs_le.mp hj
    exact abs_le.mpr (by omega)
  rw [shifted_weighted_matrix_residue R L (K + 2) B A I J d hba (by omega) hIJ (by omega) (-j - 1) hj',
    VPVNP.Crossing.matrix_vacuum_exchange R L A B d hd]
  simp only [Units.smul_def, zsmul_eq_mul, pow_succ (-1 : R) d]
  ring

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedModeIdentity
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators
open LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- Opposite-order fermionic modes recover the vacuum pairing times the
identity matrix, at any shift inside the enlarged cutoff. -/
theorem shifted_operator_identity (L K : ℕ) (A B I J : Index L) (d : ℕ) (s : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hcut : Lemmata.FockCircuits.doubledEnergy J.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (hs : |-2 * s - 2| ≤ K) :
    (∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
      (let q := 2 * s + (Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
       (diagonal R L (-q) (Pi.single A 1) * diagonal R L q (Pi.single B 1)) I J -
         (-1 : R) ^ (A.val.sort.length * B.val.sort.length) *
           (diagonal R L q (Pi.single B 1) * diagonal R L (-q) (Pi.single A 1)) I J)) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let energy : Index L → ℤ := fun i => Lemmata.FockCircuits.doubledEnergy i.val
  let aMat := matrix R L (Pi.single A 1)
  let bMat := matrix R L (Pi.single B 1)
  have hA : energyField energy (Lemmata.FockCircuits.doubledEnergy A.val) aMat = scaledMatrix R L A := by
    apply Matrix.ext
    intro i j
    exact (scaledMatrix_eq_monomial R L A i j).symm
  have hB : bMat.map C = constantMatrix R L B := rfl
  by_cases hij : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val
  · have hgrade : energy I = energy J := congrArg Nat.cast hij
    have hdegree : 2 * (d : ℤ) + 2 = (Lemmata.FockCircuits.doubledEnergy A.val : ℤ) + Lemmata.FockCircuits.doubledEnergy B.val := by
      simp only [sourceEnergy_sort] at hd
      omega
    have readout := shifted_supercommutator_readout energy aMat bMat
      (Lemmata.FockCircuits.doubledEnergy A.val) (Lemmata.FockCircuits.doubledEnergy B.val) s
      ((-1 : R) ^ (A.val.sort.length * B.val.sort.length)) d hdegree I J hgrade
    rw [hA, hB] at readout
    have hidx : 2 * (-s - 1) = -2 * s - 2 := by ring
    have hres := shifted_weighted_matrix_residue_all R L K A B I J d hd hij
      (by omega) (-s - 1) (hidx ▸ hs)
    rw [hidx] at hres
    apply readout.symm.trans
    simpa only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] using hres
  · have hne : I ≠ J := fun e => hij (congrArg (fun x : Index L => Lemmata.FockCircuits.doubledEnergy x.val) e)
    have hgrade : energy I ≠ energy J := by dsimp [energy]; omega
    simp only [hne, ↓reduceIte, zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    let q : ℤ := 2 * s + (Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
    have hforward := opposite_modes_off_energy energy aMat bMat (-q) I J hgrade
    have hreverse := opposite_modes_off_energy energy bMat aMat q I J hgrade
    rw [neg_neg] at hforward
    change _ * ((energyMode energy aMat (-q) * energyMode energy bMat q) I J -
      _ * (energyMode energy bMat q * energyMode energy aMat (-q)) I J) = _
    rw [hforward, hreverse, mul_zero, sub_zero, mul_zero]

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedBlockCuts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {S I J : Type*} [Fintype S]

omit [Fintype S] in
/-- A matrix entry in its energy-difference diagonal has exactly the specified
change of energy, including for negative shifts. -/
private theorem homogeneous_energyMode (energy : S → ℤ) (A : Matrix S S ℤ) (h : ℤ) :
    ModeHomogeneous energy h (fun b => energyMode energy A (2 * b + h)) := by
  intro b out input hn
  by_cases he : energy out - energy input = 2 * b + h
  · omega
  · exact (hn (by simp [energyMode, he])).elim

/-- Apply the two finite cut bounds to an energy-mode residue identity. -/
theorem shiftedBlockCuts_of_modes [DecidableEq S] (energy : S → ℤ)
    (h h' H E s : ℤ) (m d : ℕ) (hdeg : 2 * (d : ℤ) + 2 = h + h')
    (hh : h ≤ H) (hh' : h' ≤ H) (X : I → Matrix S S ℤ)
    (Y : J → Matrix S S ℤ) (C : I → J → ℤ)
    (hres : ∀ i j (out input : Cutoff energy E),
      (∑ a : Fin (d + 1), multiplier d a.val *
        (let q := 2 * s + h' - 2 * (a : ℕ)
         (energyMode energy (X i) (-q) * energyMode energy (Y j) q) out.val input.val -
           (-1 : ℤ) ^ (m * m) *
             (energyMode energy (Y j) q * energyMode energy (X i) (-q)) out.val input.val)) =
          C i j * (if out = input then 1 else 0)) :
    ShiftedBlockCuts energy H E s d C := by
  obtain ⟨p, q, r, t, hf⟩ := shiftedBlockFactorization energy h h' H E s m d
    (by omega) hh hh' (fun i b => energyMode energy (X i) (2 * b + h))
    (fun j b => energyMode energy (Y j) (2 * b + h'))
    (fun i => homogeneous_energyMode _ _ _) (fun j => homogeneous_energyMode _ _ _)
  refine ⟨p, q, r, t, ?_⟩
  intro i j out input
  rw [← hf i j out input, ← hres i j out input]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  have hfirst : 2 * firstExponent d s a + h = -(2 * s + h' - 2 * (a : ℕ)) := by
    unfold firstExponent
    omega
  have hsecond : 2 * secondExponent s a + h' = 2 * s + h' - 2 * (a : ℕ) := by
    unfold secondExponent
    omega
  rw [hfirst, hsecond]

open Lemmata.FockCircuits.FiniteIdentity

/-- The integral block tensor from the finite exterior-algebra operators in Appendix B.
All terminal states in the energy cutoff are included. -/
theorem fock_block_cuts (L K H E h h' m d : ℕ) (s : ℤ)
    (A : I → Index L) (B : J → Index L)
    (hA : ∀ i, Lemmata.FockCircuits.doubledEnergy (A i).val = h)
    (hB : ∀ j, Lemmata.FockCircuits.doubledEnergy (B j).val = h')
    (hcA : ∀ i, (A i).val.card = m) (hcB : ∀ j, (B j).val.card = m)
    (hd : 2 * d + 2 = h + h') (hh : h ≤ H) (hh' : h' ≤ H)
    (hcut : E + K + H + 4 ≤ 2 * L) (hs : |2 * (-s - 1)| ≤ K) :
    ShiftedBlockCuts (fun x : Index L => (Lemmata.FockCircuits.doubledEnergy x.val : ℤ))
      H E s d (fun i j => matrix ℤ L (Pi.single (A i) 1) ⟨∅, by simp⟩ (B j)) := by
  let energy : Index L → ℤ := fun x => Lemmata.FockCircuits.doubledEnergy x.val
  apply shiftedBlockCuts_of_modes energy h h' H E s m d (by omega) (by omega) (by omega)
    (fun i => matrix ℤ L (Pi.single (A i) 1)) (fun j => matrix ℤ L (Pi.single (B j) 1))
  intro i j out input
  have hin : Lemmata.FockCircuits.doubledEnergy input.val.val ≤ E := by
    have he : (Lemmata.FockCircuits.doubledEnergy input.val.val : ℤ) ≤ E := input.property
    exact_mod_cast he
  have hres := shifted_operator_identity ℤ L K (A i) (B j) out.val input.val d s
    (by simpa only [sourceEnergy_sort, hA, hB] using hd)
    (by simp only [sourceEnergy_sort, hA, hB]; omega)
    (by rwa [show -2 * s - 2 = 2 * (-s - 1) by ring])
  have hdiag (U : Index L) (b : ℤ) : diagonal ℤ L b (Pi.single U 1) =
      energyMode energy (matrix ℤ L (Pi.single U 1)) b := rfl
  rw [mul_comm (matrix _ _ _ _ _)]
  simpa only [Finset.length_sort, hcA, hcB, hB, multiplier, hdiag, Subtype.val_inj] using hres

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralGeometry
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end

theorem splitTable_le (M : EndpointTable) (branch i j : Bool) :
    splitTable M branch i j ≤ M i j := by
  cases branch <;> cases i <;> simp [splitTable]

theorem columnGap_split (M : EndpointTable) (branch j : Bool) :
    columnGap (splitTable M branch) j = if branch then min (columnGap M j) (gapMidpoint M)
      else max (columnGap M j) (gapMidpoint M) := by
  cases branch
  · simp only [columnGap, splitTable, Bool.false_eq_true, ↓reduceIte, ← max_sub_sub_left,
      sub_sub_cancel]
  · simp only [columnGap, splitTable, ↓reduceIte, ← min_sub_sub_right, add_sub_cancel_left]

theorem splitTable_gapDifference (M : EndpointTable) (branch : Bool) :
    columnGap (splitTable M branch) false - columnGap (splitTable M branch) true =
      (columnGap M false - columnGap M true) / 2 := by
  have hmid : ∀ a b : ℝ, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
    intro a b hab
    constructor <;> linarith
  rcases le_total (columnGap M false) (columnGap M true) with hab | hba
  · obtain ⟨ha, hb⟩ := hmid _ _ hab
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring
  · have ha : (columnGap M false + columnGap M true) / 2 ≤ columnGap M false := by linarith
    have hb : columnGap M true ≤ (columnGap M false + columnGap M true) / 2 := by linarith
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring

theorem leafTable_le (M : EndpointTable) (path : List Bool) (i j : Bool) :
    leafTable M path i j ≤ M i j := by
  induction path generalizing M with
  | nil => rfl
  | cons branch rest ih => exact (ih (splitTable M branch)).trans (splitTable_le M branch i j)

/-- At a leaf the difference of the two column gaps is exactly the initial difference
multiplied by one half per split. -/
theorem leafTable_gapDifference (M : EndpointTable) (path : List Bool) :
    columnGap (leafTable M path) false - columnGap (leafTable M path) true =
      (columnGap M false - columnGap M true) * (1 / 2) ^ path.length := by
  induction path generalizing M with
  | nil => simp [leafTable]
  | cons branch rest ih =>
    rw [leafTable, ih, splitTable_gapDifference, List.length_cons, pow_succ]
    ring

/-- The gap in each column stays in the initial interval at every stage. -/
theorem leafTable_columnGap_mem (M : EndpointTable) (path : List Bool) {t : ℝ}
    (h : ∀ j, |columnGap M j| ≤ t) (j : Bool) : |columnGap (leafTable M path) j| ≤ t := by
  induction path generalizing M with
  | nil => exact h j
  | cons branch rest ih =>
    apply ih
    intro k
    have h₀ := abs_le.mp (h false)
    have h₁ := abs_le.mp (h true)
    have hmid : -t ≤ gapMidpoint M ∧ gapMidpoint M ≤ t := by
      unfold gapMidpoint
      constructor <;> linarith
    have hk := abs_le.mp (h k)
    rw [columnGap_split, abs_le]
    cases branch <;> simp [hk.1, hk.2, hmid.1, hmid.2]

private theorem coupling_mass₀_le_one {u v : ℝ} (π : EndpointCoupling u v) :
    π.mass false false ≤ 1 := by
  linarith only [π.row₀, π.row₁, π.nonneg false true, π.nonneg true false, π.nonneg true true]

/-- Equal marginals force the signed difference of joint masses to be a multiple of the
alternating table. Only the difference of the two column gaps contributes to its cost. -/
theorem coupling_cost_sub {u v : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable) :
    ρ.cost M - π.cost M = (ρ.mass false false - π.mass false false) *
      (columnGap M false - columnGap M true) := by
  let e := ρ.mass false false - π.mass false false
  have h₀₁ : ρ.mass false true = π.mass false true - e := by dsimp [e]; linarith only [ρ.row₀, π.row₀]
  have h₁₀ : ρ.mass true false = π.mass true false - e := by dsimp [e]; linarith only [ρ.col₀, π.col₀]
  have h₁₁ : ρ.mass true true = π.mass true true + e := by linarith only [ρ.row₁, π.row₁, h₁₀]
  simp only [EndpointCoupling.cost, columnGap, h₀₁, h₁₀, h₁₁, e]
  ring

/-- The scalar coupling estimate at depth `path.length` in Appendix A.3. In particular
`ρ` can be the independent coupling, while `π` may be any coupling of the endpoints. -/
theorem coupling_leaf_bound {u v t : ℝ} (ρ π : EndpointCoupling u v)
    (M : EndpointTable) (h : ∀ j, |columnGap M j| ≤ t) (path : List Bool) :
    ρ.cost (leafTable M path) ≤ π.cost M + 2 * t * (1 / 2) ^ path.length := by
  have hmass : |ρ.mass false false - π.mass false false| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [coupling_mass₀_le_one π, coupling_mass₀_le_one ρ,
      π.nonneg false false, ρ.nonneg false false]
  have hgap : |columnGap M false - columnGap M true| ≤ 2 * t := by
    exact (abs_sub _ _).trans (by linarith only [h false, h true])
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ path.length := by positivity
  have hleaf : π.cost (leafTable M path) ≤ π.cost M := by
    have hw (i j : Bool) := mul_le_mul_of_nonneg_left (leafTable_le M path i j) (π.nonneg i j)
    unfold EndpointCoupling.cost
    linarith only [hw false false, hw false true, hw true false, hw true true]
  have habs : |ρ.cost (leafTable M path) - π.cost (leafTable M path)| ≤
      2 * t * (1 / 2) ^ path.length := by
    rw [coupling_cost_sub, leafTable_gapDifference, abs_mul, abs_mul, abs_of_nonneg hpow]
    calc _ ≤ 1 * (2 * t * (1 / 2) ^ path.length) :=
            mul_le_mul hmass (mul_le_mul_of_nonneg_right hgap hpow) (by positivity) (by norm_num)
         _ = _ := one_mul _
  linarith only [hleaf, (le_abs_self _).trans habs]

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CouplingAmplification
section

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace SpectralGeometry

/-- At the chosen level both normalized crossing factors obey their target bounds for
each finite wire dimension `q ≥ 2`. -/
theorem couplingLevel_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t) :
    let b := couplingLevel q t N
    1 ≤ b ∧ b < q ∧
      ((q.choose (b + 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ gapMidpoint N ∧
      ((q.choose (b - 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ (-gapMidpoint N) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_le_one.trans hq₁
  have hmid : -t ≤ gapMidpoint N ∧ gapMidpoint N ≤ t := by
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hgap false)
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hgap true)
    unfold gapMidpoint
    constructor <;> linarith
  have hlo := Real.rpow_le_rpow_of_exponent_le hq₁
    ((le_div_iff₀ ht).2 (by simpa only [neg_one_mul] using hmid.1) :
      (-1 : ℝ) ≤ gapMidpoint N / t)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq₁
    ((div_le_iff₀ ht).2 (by simpa only [one_mul] using hmid.2) : gapMidpoint N / t ≤ 1)
  rw [Real.rpow_neg hq₀, Real.rpow_one, ← one_div] at hlo
  rw [Real.rpow_one] at hhi
  obtain ⟨hb, hbq, hu, hd⟩ := ExteriorLevelRates.level_bounds hq hlo hhi
  refine ⟨hb, hbq, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity) hu.2 ht.le
    rwa [← Real.rpow_mul hq₀, div_mul_cancel₀ _ ht.ne'] at h
  · rw [← Real.rpow_neg hq₀] at hd
    have h := Real.rpow_le_rpow (by positivity) hd.2 ht.le
    rwa [← Real.rpow_mul hq₀, neg_mul, div_mul_cancel₀ _ ht.ne'] at h

/-- The normalized endpoint bounds at both children of an Appendix A.3 split. -/
theorem split_endpoint_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N F : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t)
    (hF₀ : ∀ i j, 0 ≤ F i j) (hF : ∀ i j, F i j ≤ (q : ℝ) ^ N i j)
    {G : Bool → EndpointTable} (hG : ∀ branch i j, G branch i j ≤ F i j)
    (hplus : ∀ j, G true false j ≤
      ((q.choose (couplingLevel q t N + 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F true j)
    (hminus : ∀ j, G false true j ≤
      ((q.choose (couplingLevel q t N - 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F false j)
    (branch i j : Bool) : G branch i j ≤ (q : ℝ) ^ splitTable N branch i j := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_lt_one.trans_le hq₁
  have hm : Monotone (fun r : ℝ ↦ (q : ℝ) ^ r) :=
    fun _ _ h ↦ Real.rpow_le_rpow_of_exponent_le hq₁ h
  obtain ⟨_, _, hup, hdown⟩ := couplingLevel_bounds hq ht hgap
  have hsame := (hG branch i j).trans (hF i j)
  cases branch <;> cases i
  · exact hsame
  · change G false true j ≤ (q : ℝ) ^ min (N true j) (N false j - gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [sub_eq_add_neg, Real.rpow_add hq₀, mul_comm]
    exact (hminus j).trans (mul_le_mul hdown (hF false j) (hF₀ false j) (by positivity))
  · change G true false j ≤ (q : ℝ) ^ min (N false j) (N true j + gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [Real.rpow_add hq₀, mul_comm]
    exact (hplus j).trans (mul_le_mul hup (hF true j) (hF₀ true j) (by positivity))
  · exact hsame

/-- The cost table at an appended child agrees with one more split of the current table. -/
theorem leafTable_append_child (M : EndpointTable) (p : List Bool) (b : Bool) :
    leafTable M (p ++ [b]) = splitTable (leafTable M p) b := by
  induction p generalizing M with
  | nil => rfl
  | cons c p ih => exact ih (splitTable M c)

/-- Propagating normalized endpoint estimates from the root to any path of the given depth. -/
theorem endpoint_tree_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (a : ℕ)
    (M : EndpointTable) (hgap : ∀ j, |columnGap M j| ≤ t) (F : List Bool → EndpointTable)
    (hF₀ : ∀ p i j, 0 ≤ F p i j) (hroot : ∀ i j, F [] i j ≤ (q : ℝ) ^ M i j)
    (hsame : ∀ p : List Bool, p.length < a → ∀ b i j, F (p ++ [b]) i j ≤ F p i j)
    (hplus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [true]) false j ≤ ((q.choose (b + 1) : ℝ) / q.choose b) ^ t * F p true j)
    (hminus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [false]) true j ≤ ((q.choose (b - 1) : ℝ) / q.choose b) ^ t * F p false j) :
    ∀ p : List Bool, p.length ≤ a → ∀ i j, F p i j ≤ (q : ℝ) ^ leafTable M p i j := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact fun _ ↦ hroot
  | append_singleton p b ih =>
    intro hp i j
    have hp' : p.length < a := by simpa using hp
    rw [leafTable_append_child]
    exact split_endpoint_bounds hq ht (leafTable_columnGap_mem M p hgap) (hF₀ p) (ih hp'.le)
      (G := fun b ↦ F (p ++ [b])) (hsame p hp') (hplus p hp') (hminus p hp') b i j

/-- The independent endpoint estimate (A.4) passes to normalized values because
its exponents sum to one. Applies to any coupling with these marginals. -/
theorem normalized_endpoint_product_bound {u v q D W : ℝ} (ρ : EndpointCoupling u v)
    {F N : EndpointTable} (hq : 0 < q) (hD : 0 < D) (hF₀ : ∀ i j, 0 ≤ F i j)
    (hW : W ≤ ∏ i, ∏ j, (F i j) ^ ρ.mass i j) (hF : ∀ i j, F i j / D ≤ q ^ N i j) :
    W / D ≤ q ^ ρ.cost N := by
  have hmass : (∑ i, ∑ j, ρ.mass i j) = 1 := by
    simp only [Fintype.sum_bool]
    linarith only [ρ.row₀, ρ.row₁]
  have hcost : (∑ i, ∑ j, N i j * ρ.mass i j) = ρ.cost N := by
    simp only [Fintype.sum_bool, EndpointCoupling.cost]; ring
  have hprod (x : ℝ) (hx : 0 < x) (p : EndpointTable) :
      (∏ i, ∏ j, x ^ p i j) = x ^ (∑ i, ∑ j, p i j) := by
    simp_rw [Real.rpow_sum_of_pos hx]
  calc W / D ≤ (∏ i, ∏ j, (F i j) ^ ρ.mass i j) / D := div_le_div_of_nonneg_right hW hD.le
       _ = ∏ i, ∏ j, (F i j / D) ^ ρ.mass i j := by
         simp_rw [Real.div_rpow (hF₀ _ _) hD.le, Finset.prod_div_distrib]
         rw [hprod D hD, hmass, Real.rpow_one]
       _ ≤ ∏ i, ∏ j, (q ^ N i j) ^ ρ.mass i j := by
         apply Finset.prod_le_prod
         · exact fun i _ ↦ Finset.prod_nonneg fun j _ ↦
             Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
         · intro i _
           apply Finset.prod_le_prod
           · exact fun j _ ↦ Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
           · exact fun j _ ↦ Real.rpow_le_rpow (div_nonneg (hF₀ i j) hD.le) (hF i j) (ρ.nonneg i j)
       _ = q ^ ρ.cost N := by
         simp_rw [← Real.rpow_mul hq.le]
         rw [hprod q hq, hcost]

/-- A depth-`a` tree with subadditive parent values and uniformly bounded leaf values. -/
private theorem binary_tree_bound (a : ℕ) (E : List Bool → ℝ) (B : ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ B) : E [] ≤ (2 : ℝ) ^ a * B := by
  have descend (r : ℕ) (p : List Bool) (h : p.length + r = a) : E p ≤ (2 : ℝ) ^ r * B := by
    induction r generalizing p with
    | zero => simpa only [pow_zero, one_mul] using hleaf p (by omega)
    | succ r ih =>
      have hchild (b : Bool) : E (p ++ [b]) ≤ (2 : ℝ) ^ r * B :=
        ih _ (by simp only [List.length_append, List.length_singleton]; omega)
      calc E p ≤ E (p ++ [true]) + E (p ++ [false]) := hsplit p (by omega)
           _ ≤ (2 : ℝ) ^ r * B + 2 ^ r * B := add_le_add (hchild true) (hchild false)
           _ = (2 : ℝ) ^ (r + 1) * B := by rw [pow_succ]; ring
  exact descend a [] (by simp)

/-- The root is at most `2 ^ a` times the common coupling bound for the leaves. -/
theorem coupling_tree_bound {u v t q : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable)
    (hgap : ∀ j, |columnGap M j| ≤ t) (hq : 1 ≤ q) (a : ℕ) (E : List Bool → ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ q ^ ρ.cost (leafTable M p)) :
    E [] ≤ (2 : ℝ) ^ a * q ^ (π.cost M + 2 * t * (1 / 2) ^ a) := by
  apply binary_tree_bound a E _ hsplit
  intro p hp
  apply (hleaf p hp).trans (Real.rpow_le_rpow_of_exponent_le hq ?_)
  simpa only [hp] using coupling_leaf_bound ρ π M hgap p

/-- A fixed dyadic prefactor vanishes from the exponential rate as the power tends to infinity.
The remaining error tends to zero as the precision index increases. -/
theorem le_of_dyadic_amplification {d cost t : ℝ}
    (h : ∀ a n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n) ^ d ≤
      (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ (cost + 2 * t * (1 / 2) ^ a)) :
    d ≤ cost := by
  let rate (a : ℕ) := cost + 2 * t * (1 / 2 : ℝ) ^ a
  have hfixed (a : ℕ) : d ≤ rate a := by
    have hlim : Tendsto (fun n : ℕ ↦ (a : ℝ) / n + rate a) atTop (𝓝 (rate a)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).add_const (rate a)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hpow : ((2 : ℝ) ^ n) ^ d ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ rate a := h a n hn
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast 2 a,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_le_rpow_left_iff (by norm_num)] at hpow
    apply (mul_le_mul_iff_right₀ hn_pos).mp
    rw [mul_add, mul_comm _ (_ / _), div_mul_cancel₀ _ hn_pos.ne']
    exact hpow
  have hlim : Tendsto rate atTop (𝓝 cost) := by
    have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [rate] using (hhalf.const_mul (2 * t)).const_add cost
  exact ge_of_tendsto' hlim hfixed

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.VacuumPairing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  {n : ℕ}

/-- The coordinate of a wedge on an ordered set of modes is a determinant. -/
private theorem wedge_coefficient_det (b : Module.Basis I R M)
    (B : Set.powersetCard I n) (v : Fin n → M) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B.val =
      (Matrix.of fun i j ↦ b.repr (v i) (B.val.orderEmbOfFin B.prop j)).det := by
  classical
  have h : (b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype =
      (b.exteriorPower n).coord B := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  change ((b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype)
      (exteriorPower.ιMulti R n v) = _
  rw [h, exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- A homogeneous wedge has no coordinate in another occupation degree. -/
private theorem wedge_coefficient_eq_zero_of_card_ne (b : Module.Basis I R M)
    (B : Finset I) (v : Fin n → M) (hB : B.card ≠ n) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B = 0 := by
  classical
  have h : (b.ExteriorAlgebra.coord B).comp (⋀[R]^n M).subtype = 0 := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis,
      Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h ↦ hB (h ▸ C.prop))
  exact LinearMap.congr_fun h (exteriorPower.ιMulti R n v)

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Set.powersetCard
open scoped BigOperators

/-- At the empty output only deletion modes contribute, in increasing source order. -/
private theorem rightProjection_kernel_single_one (R : Type*) [CommRing R] (L : ℕ) (A : Index L) :
    rightProjection R (kernel R L (Pi.single A 1)) =
      ExteriorAlgebra.ιMulti R A.val.card (fun i => finiteVector R L
        (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R))) := by
  classical
  rw [kernel, realize_single, one_smul, map_mul, rightProjection_kernel, mul_one]
  change ExteriorAlgebra.map (rightParticle R)
    (ExteriorAlgebra.map (substitution R L)
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra A.val)) = _
  rw [ExteriorAlgebra.basis_apply_ofCard (n := A.val.card) _ rfl]
  unfold ExteriorAlgebra.ιMulti_family
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp [Function.comp_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The vacuum matrix entry on an equal-cardinality sector is the signed
minor of the divided-derivative contraction matrix in Appendix B. -/
theorem vacuum_matrix_det (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card = A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      (dualSign B.val : R) *
        (Matrix.of fun i j : Fin A.val.card =>
          (negativeCoefficient (A.val.orderEmbOfFin rfl i) (B.val.orderEmbOfFin h j) : R)).det := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = _
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  have coeff := wedge_coefficient_det (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard h)
    (fun i => finiteVector R L (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R)))
  rw [show (Fock.basis R).repr _ B.val = _ from coeff]
  congr 2
  ext i j
  change finiteVector R L _ (B.val.orderEmbOfFin h j) = _
  exact finiteVector_apply R L _ ⟨_, Finset.mem_range.mp ((Finset.mem_powerset.mp B.property)
    (B.val.orderEmbOfFin_mem h j))⟩

/-- Unequal occupation sectors have zero vacuum pairing. -/
theorem vacuum_matrix_eq_zero_of_card_ne (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card ≠ A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B = 0 := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = 0
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  exact mul_eq_zero_of_right _ (wedge_coefficient_eq_zero_of_card_ne _ B.val _ h)

/-- The negative mode gives a sign depending on each row alone. -/
theorem det_negativeCoefficient {m : ℕ} (a b : Fin m → ℕ) :
    (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient (a i) (b j)).det =
      (-1 : ℤ) ^ (∑ i, a i) *
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ)).det := by
  simpa only [Lemmata.FockCircuits.negativeCoefficient, Nat.add_comm, Matrix.of_apply,
    Finset.prod_pow_eq_pow_sum] using
      Matrix.det_mul_column (fun i => (-1 : ℤ) ^ a i)
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ))

/-- With the order reversal from the vacuum contraction, the signed matrix is
exactly the integral pairing in each energy sector of Appendix B. -/
theorem signed_det_negativeCoefficient_eq_sectorPairing {n m bound : ℕ}
    (I J : EnergySector n m bound) :
    (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient
        (Set.powersetCard.ofFinEmbEquiv.symm I.val i).val
        (Set.powersetCard.ofFinEmbEquiv.symm J.val j).val).det =
      sectorPairing n m bound I J := by
  rw [det_negativeCoefficient, ← mul_assoc, ← pow_add]
  rfl

private theorem vacuum_matrix_det_of_card {m L : ℕ} (I J : Index L)
    (hI : I.val.card = m) (hJ : J.val.card = m) :
    matrix ℤ L (Pi.single I 1) ⟨∅, by simp⟩ J = (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => negativeCoefficient (I.val.orderEmbOfFin hI i)
          (J.val.orderEmbOfFin hJ j)).det := by
  subst m
  rw [vacuum_matrix_det ℤ I J hJ, dualSign, hJ, Nat.choose_two_right]
  rfl

/-- The vacuum coefficient in the finite operator identity is the paper's
integral pairing, with identical orderings of the rows and columns. -/
theorem vacuum_matrix_sectorPairing {n m bound L : ℕ} (hn : n ≤ L)
    (I J : EnergySector n m bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.val) =
      sectorPairing n m bound I J := by
  rw [vacuum_matrix_det_of_card _ _ (sectorIndex_card hn I.val) (sectorIndex_card hn J.val),
    ← sectorIndex_order, ← sectorIndex_order]
  exact signed_det_negativeCoefficient_eq_sectorPairing I J

/-- The simultaneous matrix of vacuum entries on all nonempty states of bounded
energy is the integral block matrix from Appendix B. -/
theorem vacuum_matrix_crossingPairing {n bound L : ℕ} (hn : n ≤ L)
    (I J : Σ m : Fin n, EnergySector n (m.val + 1) bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.2.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.2.val) =
      crossingPairing n bound I J := by
  obtain ⟨i, I⟩ := I
  obtain ⟨j, J⟩ := J
  by_cases h : i = j
  · subst j
    rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
    exact vacuum_matrix_sectorPairing hn I J
  · rw [crossingPairing, Matrix.blockDiagonal'_apply_ne
      (fun k : Fin n => sectorPairing n (k.val + 1) bound) I J h]
    apply vacuum_matrix_eq_zero_of_card_ne
    simp only [sectorIndex_card]
    exact fun hij => h (Fin.ext (by omega))

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ExteriorLevels
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.ExteriorLevels

open Lemmata.FockCircuits

theorem indexSet_injective {Q b : ℕ} : Function.Injective (@indexSet Q b) := by
  intro s t h
  exact Subtype.ext (Finset.map_injective Fin.valEmbedding h)

variable (R : Type*) [CommRing R]

private theorem level_expansion {Q b : ℕ} (x : Fock R)
    (hx : x = 0 ∨ ∃ (γ : Level Q b) (c : R), x = c • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, (Fock.basis R).repr x (indexSet γ) • Fock.basis R (indexSet γ) = x := by
  classical
  rcases hx with rfl | ⟨δ, c, rfl⟩
  · simp
  · rw [Finset.sum_eq_single δ]
    · simp
    · intro γ _ hγ
      simp [Ne.symm (indexSet_injective.ne hγ)]
    · simp

private theorem create_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.create R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b+1)) (c : R),
        Fock.create R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · exact Or.inl (Fock.create_basis_of_mem R ((mem_indexSet α i).2 hi))
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R (i := i.val) ((mem_indexSet α i).not.mpr hi)
    let γ : Level Q (b+1) := ⟨insert i α.val, by rw [Finset.card_insert_of_notMem hi, α.property]⟩
    have hγ : indexSet γ = insert i.val (indexSet α) := Finset.map_insert Fin.valEmbedding _ _
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩

private theorem contract_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.contract R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b-1)) (c : R),
        Fock.contract R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R ((mem_indexSet α i).2 hi)
    let γ : Level Q (b-1) := ⟨α.val.erase i, by rw [Finset.card_erase_of_mem hi, α.property]⟩
    have hγ : indexSet γ = (indexSet α).erase i.val := by
      exact Finset.map_erase Fin.valEmbedding α.val i
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩
  · exact Or.inl (Fock.contract_basis_of_not_mem R ((mem_indexSet α i).not.mpr hi))

private theorem entry_comp {Q a b c : ℕ} (f g : Fock R →ₗ[R] Fock R)
    (β : Level Q c) (α : Level Q a)
    (hg : g (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q b) (r : R), g (Fock.basis R (indexSet α)) = r • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, entry R f β γ * entry R g γ α =
      entry R (f.comp g) β α := by
  let ev := ((Fock.basis R).coord (indexSet β)).comp f
  have hx := congrArg ev (level_expansion R _ hg)
  simp only [map_sum, map_smul, smul_eq_mul] at hx
  simpa only [entry, ev, LinearMap.comp_apply, Module.Basis.coord_apply, mul_comm] using hx

/-- Equation (A.1) in the bounded subset basis. The two intermediate sums
have `Q.choose (b+1)` and `Q.choose (b-1)` terms, respectively. -/
theorem matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ γ : Level Q (b-1), entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if i = j ∧ β = α then 1 else 0 := by
  classical
  rw [entry_comp R _ _ _ _ (create_level R i α), entry_comp R _ _ _ _ (contract_level R j α)]
  have h := congrArg ((Fock.basis R).coord (indexSet β))
    (Fock.contract_create_add_create_contract R j i (Fock.basis R (indexSet α)))
  simp only [map_add, Module.Basis.coord_apply] at h
  unfold entry
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.single_apply, indexSet_injective.eq_iff, eq_comm]
  · simp [Ne.symm (Fin.val_injective.ne hij), hij]

/-- A single pair of integer matrix families gives (A.1) after base change
to any commutative ring, including fields of characteristic two. -/
theorem int_matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), (entry ℤ (Fock.contract ℤ j) β γ : R) *
      (entry ℤ (Fock.create ℤ i) γ α : R)) +
    (∑ γ : Level Q (b-1), (entry ℤ (Fock.create ℤ i) β γ : R) *
      (entry ℤ (Fock.contract ℤ j) γ α : R)) =
      if i = j ∧ β = α then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (matrix_car ℤ i j β α)
  simpa only [map_add, map_sum, map_mul, apply_ite, map_one, map_zero, Int.coe_castRingHom] using h

/-- Contracting the old marked index against the two orders in (A.1) gives
the original coefficient at the new index times the identity wire. -/
theorem matrix_car_apply {Q b : ℕ} (T : Fin Q → R) (i : Fin Q) (β α : Level Q b) :
    (∑ j, T j * ∑ γ : Level Q (b+1),
      entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ j, T j * ∑ γ : Level Q (b-1),
      entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if β = α then T i else 0 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, matrix_car]
  by_cases h : β = α <;> simp [h]

end WireTensor.ExteriorLevels

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MetricMidpoints
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- In a complete metric space with exact midpoints, every segment admits
a point at each fraction of its length. -/
theorem exists_fractionalPoint_of_midpoints [CompleteSpace X]
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (a b : X) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ z, dist a z = t * dist a b ∧ dist z b = (1 - t) * dist a b := by
  classical
  choose mid mid_left mid_right using hm
  let step (p : X × X) : X × X :=
    if dist a p.1 + dist p.1 p.2 / 2 ≤ t * dist a b then (mid p.1 p.2, p.2)
    else (p.1, mid p.1 p.2)
  let p : ℕ → X × X := Nat.rec (a, b) fun _ prev => step prev
  have bracket (n : ℕ) :
      dist a (p n).1 ≤ t * dist a b ∧
      dist (p n).2 b ≤ (1 - t) * dist a b ∧
      dist a (p n).1 + dist (p n).1 (p n).2 + dist (p n).2 b ≤ dist a b ∧
      dist (p n).1 (p n).2 = dist a b * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      change dist a a ≤ _ ∧ dist b b ≤ _ ∧ dist a a + dist a b + dist b b ≤ _ ∧ dist a b = _
      simp only [dist_self, zero_add, add_zero, pow_zero, mul_one, le_refl, and_true]
      exact ⟨mul_nonneg ht₀ dist_nonneg, mul_nonneg (sub_nonneg.mpr ht₁) dist_nonneg⟩
    | succ n ih =>
      obtain ⟨hl, hr, hpath, hlen⟩ := ih
      let l := (p n).1
      let r := (p n).2
      have hL := dist_triangle a l (mid l r)
      have hR := dist_triangle (mid l r) r b
      rw [mid_left] at hL
      rw [mid_right] at hR
      change dist a (step (l, r)).1 ≤ _ ∧ dist (step (l, r)).2 b ≤ _ ∧
        dist a (step (l, r)).1 + dist (step (l, r)).1 (step (l, r)).2 +
          dist (step (l, r)).2 b ≤ _ ∧ dist (step (l, r)).1 (step (l, r)).2 = _
      change dist a l + dist l r + dist r b ≤ _ at hpath
      change dist l r = _ at hlen
      by_cases hc : dist a l + dist l r / 2 ≤ t * dist a b
      · simp only [step, ite_eq_left hc, mid_right, pow_succ]
        exact ⟨hL.trans hc, hr, by linarith only [hL, hpath], by rw [hlen]; ring⟩
      · simp only [step, ite_eq_right hc, mid_left, pow_succ]
        exact ⟨hl, by linarith only [hc, hR, hpath], by linarith only [hR, hpath],
          by rw [hlen]; ring⟩
  have hstep (n : ℕ) : dist (p n).1 (p (n + 1)).1 ≤ dist a b * (1 / 2 : ℝ) ^ n := by
    change dist (p n).1 (step (p n)).1 ≤ _
    rw [← (bracket n).2.2.2]
    unfold step
    split
    · rw [mid_left]
      linarith only [dist_nonneg (x := (p n).1) (y := (p n).2)]
    · simp
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) (dist a b) (by norm_num) hstep)
  have hleft : dist a z ≤ t * dist a b :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hz) tendsto_const_nhds
      (fun n => (bracket n).1)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hlen : Tendsto (fun n : ℕ => dist a b * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (dist a b)
  have hright : dist z b ≤ (1 - t) * dist a b := by
    have bound := hlen.add_const ((1 - t) * dist a b)
    rw [zero_add] at bound
    refine le_of_tendsto_of_tendsto' (hz.dist tendsto_const_nhds) bound fun n => ?_
    have tri := dist_triangle (p n).1 (p n).2 b
    rw [(bracket n).2.2.2] at tri
    exact tri.trans (add_le_add_right (bracket n).2.1 _)
  exact ⟨z, by linarith only [hleft, hright, dist_triangle a z b],
    by linarith only [hleft, hright, dist_triangle a z b]⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.FractionalGeodesic
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [MetricSpace X]

/-- Unique fractional points determine a constant-speed segment between each pair. -/
theorem exists_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃ g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  choose g hg using fun t => (h a b t).exists
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
      dist (g s) (g t) = ((t : ℝ) - s) * dist a b := by
    rcases lt_or_eq_of_le hst with hlt | heq
    · have ht : (t : ℝ) ≠ 0 := ne_of_gt (lt_of_le_of_lt s.property.1 hlt)
      let u : unitInterval := ⟨(s : ℝ) / t, unitInterval.div_mem s.property.1 t.property.1 hst⟩
      obtain ⟨z, hl, hr⟩ := (h a (g t) u).exists
      have hzleft : dist a z = (s : ℝ) * dist a b := by
        rw [hl, (hg t).1]
        change (s : ℝ) / t * ((t : ℝ) * _) = _
        field_simp
      have hzstep : dist z (g t) = ((t : ℝ) - s) * dist a b := by
        rw [hr, (hg t).1]
        change (1 - (s : ℝ) / t) * ((t : ℝ) * _) = _
        field_simp
      have hzright : dist z b = (1 - (s : ℝ)) * dist a b := by
        have upper := dist_triangle z (g t) b
        rw [hzstep, (hg t).2] at upper
        have lower := dist_triangle a z b
        rw [hzleft] at lower
        linarith only [upper, lower]
      rwa [(h a b s).unique ⟨hzleft, hzright⟩ (hg s)] at hzstep
    · have : s = t := Subtype.ext heq
      subst t
      simp
  refine ⟨g, ?_, ?_, fun s t => ?_⟩
  · exact (eq_of_dist_eq_zero (by simpa using (hg 0).1)).symm
  · exact eq_of_dist_eq_zero (by simpa using (hg 1).2)
  · rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [ordered s t hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    · rw [dist_comm, ordered t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]

/-- Any two constant-speed segments with these endpoints agree at every parameter. -/
theorem existsUnique_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  have atFraction (g : unitInterval → X) (hg₀ : g 0 = a) (hg₁ : g 1 = b)
      (hg : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) (t : unitInterval) :
      dist a (g t) = (t : ℝ) * dist a b ∧ dist (g t) b = (1 - (t : ℝ)) * dist a b := by
    constructor
    · simpa [hg₀, abs_of_nonneg t.property.1] using hg 0 t
    · simpa [hg₁, abs_sub_comm (t : ℝ) 1, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
        using hg t 1
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment h a b
  refine ⟨g, ⟨hg₀, hg₁, hg⟩, fun f ⟨hf₀, hf₁, hf⟩ => ?_⟩
  exact funext fun t => (h a b t).unique (atFraction f hf₀ hf₁ hf t) (atFraction g hg₀ hg₁ hg t)

/-- A constant-speed segment is Lipschitz, hence continuous. -/
theorem continuous_of_constantSpeed (a b : X) {g : unitInterval → X}
    (h : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) : Continuous g := by
  apply (LipschitzWith.continuous (K := nndist a b))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (g s) (g t) ≤ dist a b * dist (s : ℝ) (t : ℝ)
  rw [h, Real.dist_eq, mul_comm]

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MidpointUnion
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*}

/-- All distances of a finite configuration are read at one common stage,
including for an empty tuple. -/
theorem unionDist_finite_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {ι : Type*} [Fintype ι] (f : ι → X) :
    ∃ n, (∀ i, birth (f i) ≤ n) ∧ ∀ i j, unionDist birth d (f i) (f j) = d n (f i) (f j) := by
  let n := Finset.univ.sup (birth ∘ f)
  have h (i : ι) : birth (f i) ≤ n := Finset.le_sup (f := birth ∘ f) (Finset.mem_univ i)
  exact ⟨n, h, fun i j ↦ unionDist_eq_stage stable (h i) (h j)⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedBlocks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

theorem blockCoordinates_card_le (n H : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (BlockCoordinates n H M) ≤ n * (H + 1)^3 * Fintype.card M := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : CrossingBlock n H, (H + 1) * Fintype.card M := by
      apply Finset.sum_le_sum
      intro t _
      rw [Fintype.card_prod, Fintype.card_fin]
      apply Nat.mul_le_mul_right
      have := t.2.1.isLt
      have := t.2.2.isLt
      unfold blockPoleDegree
      omega
    _ = _ := by simp [CrossingBlock]; ring

/-- Concatenate the local factorizations and apply the inverse of the signed
integral pairing. The first summand factors on `(i, α) | (j, β)` and the second
on `(i, β) | (j, α)`. -/
theorem assembleCrossingBlocks (n H : ℕ) (Y K L : Type*)
    [Fintype K] [Fintype L] [DecidableEq Y]
    (blocks : ∀ t : CrossingBlock n H, BlockDecomposition t Y K L) :
    ∃ (a b : BlockCoordinates n H K → CrossingState n H → Y → ℤ)
      (c d : BlockCoordinates n H L → CrossingState n H → Y → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  classical
  unfold BlockDecomposition at blocks
  choose a b c d hblock using blocks
  let a' (v : BlockCoordinates n H K) := extendByZero (a v.1 v.2)
  let b' (v : BlockCoordinates n H K) := extendByZero (b v.1 v.2)
  let c' (v : BlockCoordinates n H L) := extendByZero (c v.1 v.2)
  let d' (v : BlockCoordinates n H L) := extendByZero (d v.1 v.2)
  suffices h : ∀ i j α β, ∑ k, a' k i α * b' k j β + ∑ l, c' l i β * d' l j α =
      crossingPairing n H i j * (if α = β then 1 else 0) by
    obtain ⟨a'', c'', h'⟩ :=
      normalizeCrossing a' b' c' d' _ (crossingPairing_isUnit n H) h
    exact ⟨a'', b', c'', d', h'⟩
  intro i j α β
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  let t₀ : CrossingBlock n H := (i.1, sourceGrade i, sourceGrade j)
  have off (t : CrossingBlock n H) (h : t ≠ t₀ ∨ i.1 ≠ j.1) :
      ¬(isBlockRow t i ∧ isBlockColumn t j) := by
    rintro ⟨hr, hc⟩
    obtain ⟨hm, he⟩ := Prod.mk.inj hr
    obtain ⟨hm', he'⟩ := Prod.mk.inj hc
    have ht : t = t₀ := Prod.ext hm (Prod.ext he he')
    exact h.elim (· ht) (· (hm.symm.trans hm'))
  have zero (t : CrossingBlock n H) (ht : ¬(isBlockRow t i ∧ isBlockColumn t j)) :
      ∑ k, a' ⟨t, k⟩ i α * b' ⟨t, k⟩ j β +
        ∑ l, c' ⟨t, l⟩ i β * d' ⟨t, l⟩ j α = 0 := by
    by_cases hr : isBlockRow t i
    · have hc : ¬isBlockColumn t j := fun hc => ht ⟨hr, hc⟩
      simp [b', d', extendByZero, hc]
    · simp [a', c', extendByZero, hr]
  by_cases hij : i.1 = j.1
  · rw [Finset.sum_eq_single t₀]
    · have hr : isBlockRow t₀ i := rfl
      have hc : isBlockColumn t₀ j := Prod.ext hij rfl
      simpa only [a', b', c', d', extendByZero, dite_eq_left hr, dite_eq_left hc] using
        hblock t₀ ⟨i, hr⟩ ⟨j, hc⟩ α β
    · intro t _ ht
      exact zero t (off t (.inl ht))
    · simp
  · rw [Finset.sum_eq_zero (fun t _ => zero t (off t (.inr hij)))]
    rcases i with ⟨mi, i⟩
    rcases j with ⟨mj, j⟩
    rw [crossingPairing, Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_mul]

open Lemmata.FockCircuits.FiniteIdentity

private theorem degree_of_inhabited_block {n H : ℕ} {t : CrossingBlock n H}
    (i : BlockRows t) (j : BlockColumns t) :
    2 * blockPoleDegree t + 2 = t.2.1.val + t.2.2.val := by
  have hi := Prod.mk.inj i.property
  have hj := Prod.mk.inj j.property
  have he : t.2.1.val = doubledSectorEnergy i.val.2.val := congrArg Fin.val hi.2
  have he' : t.2.2.val = doubledSectorEnergy j.val.2.val := congrArg Fin.val hj.2
  have hm := congrArg Fin.val (hi.1.symm.trans hj.1)
  rw [blockPoleDegree, he, he', doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- Integral crossing at a fixed energy cutoff and shift. The finite-mode
window contains the coefficient of both products, and the sizes of the two
intermediate spaces retain the signs of the shift. -/
theorem finiteShiftedCrossing (N B H E : ℕ) (s : ℤ)
    (hHN : H ≤ N) (hcut : E + B + H + 4 ≤ 2 * N)
    (hs : |2 * (-s - 1)| ≤ (B : ℤ)) :
    ∃ (a b : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H + 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ)
      (c d : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H - 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  apply assembleCrossingBlocks
  intro t
  classical
  by_cases ht : Nonempty (BlockRows t × BlockColumns t)
  · obtain ⟨⟨i₀, j₀⟩⟩ := ht
    let A (i : BlockRows t) := sectorIndex hHN i.val.2.val
    let C (j : BlockColumns t) := sectorIndex hHN j.val.2.val
    have hA (i : BlockRows t) : Lemmata.FockCircuits.doubledEnergy (A i).val = t.2.1.val := by
      simp only [A, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj i.property).2.symm
    have hC (j : BlockColumns t) : Lemmata.FockCircuits.doubledEnergy (C j).val = t.2.2.val := by
      simp only [C, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj j.property).2.symm
    have hcA (i : BlockRows t) : (A i).val.card = t.1.val + 1 := by
      simp only [A, sectorIndex_card, (Prod.mk.inj i.property).1]
    have hcC (j : BlockColumns t) : (C j).val.card = t.1.val + 1 := by
      simp only [C, sectorIndex_card, (Prod.mk.inj j.property).1]
    obtain ⟨p, q, r, u, hf⟩ := fock_block_cuts N B H E t.2.1.val t.2.2.val
      (t.1.val + 1) (blockPoleDegree t) s A C hA hC hcA hcC
      (degree_of_inhabited_block i₀ j₀) (Nat.le_of_lt_succ t.2.1.isLt)
      (Nat.le_of_lt_succ t.2.2.isLt) hcut hs
    refine ⟨p, q, r, u, ?_⟩
    intro i j α β
    simpa only [A, C, vacuum_matrix_crossingPairing] using (hf i j α β).symm
  · exact ⟨0, 0, 0, 0, fun i j => (ht ⟨(i, j)⟩).elim⟩

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedCrossing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

private theorem padded_contraction {K X Y : Type*} [Fintype K] {r : ℕ}
    (hr : Fintype.card K ≤ r) (f g : K → X → Y → ℤ) (i j : X) (α β : Y) :
    ∑ k, padded r f k i α * padded r g k j β = ∑ k, f k i α * g k j β := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_trunc (hf := fun k => by simp [padded, Fin.natAdd])]
  simpa [padded] using (Fintype.equivFin K).symm.sum_comp (fun k => f k i α * g k j β)

/-- Convert the state and factor indices of an integral crossing to numbered
wires, padding each cut independently to its prescribed bound. -/
theorem integralCrossing_of_factors {X Y K L : Type*}
    [Fintype X] [Fintype Y] [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    {x y plus minus : ℕ} (hx : Fintype.card X = x) (hy : Fintype.card Y = y)
    (hk : Fintype.card K ≤ plus) (hl : Fintype.card L ≤ minus)
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ k, c k i β * d k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) :
    Nonempty (IntegralCrossing x y plus minus) := by
  let ex := (Fintype.equivFinOfCardEq hx).symm
  let ey := (Fintype.equivFinOfCardEq hy).symm
  refine ⟨⟨fun k i α => padded _ a k (ex i) (ey α),
    fun k j β => padded _ b k (ex j) (ey β), fun k i β => padded _ c k (ex i) (ey β),
    fun k j α => padded _ d k (ex j) (ey α), ?_⟩⟩
  intro i j α β
  rw [padded_contraction hk, padded_contraction hl, h]
  simp

/-- Finite, integer form of the shifted crossing in doubled energy units.
The first wire omits the empty state, and the intermediate cutoffs differ by
twice the Laurent coefficient shift. -/
theorem integral_shifted_crossing (H E : ℕ) (s : ℤ) :
    Nonempty (IntegralCrossing (cutoffCount H - 1) (cutoffCount E)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H + 2*s).toNat)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H - 2*s).toNat)) := by
  let B := (2*(-s-1)).natAbs
  let N := E + B + H + 4
  have hs : |2*(-s-1)| ≤ (B : ℤ) := by simp [B]
  obtain ⟨a, b, c, d, hid⟩ := finiteShiftedCrossing N B H E s (by dsimp [N]; omega)
    (by dsimp [N]; omega) hs
  have bound (v : ℤ) : Fintype.card (BlockCoordinates H H (CrossingCutoff N v)) ≤
      (H+1)^4 * cutoffCount v.toNat := by
    apply (blockCoordinates_card_le H H (CrossingCutoff N v)).trans
    apply Nat.mul_le_mul _ (modeCutoff_card_le N v)
    calc
      H * (H+1)^3 ≤ (H+1) * (H+1)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^4 := by ring
  exact integralCrossing_of_factors (crossingState_card H) (modeCutoff_card_eq N E (by dsimp [N]; omega))
    (bound _) (bound _) a b c d hid

/-- Theorem 3.1 of *VP and VNP differ over every field*. For two prescribed
wire rates and one signed shift, the same integer tensors work over every field.
The limits of the two factor bounds are distinct when the shift is nonzero.
The ordinary flattening ranks follow from `IntegralCrossing.flatteningRanks`. -/
theorem shiftedCrossing (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    ∃ x y plus minus : ℕ → ℕ,
      Tendsto (fun n : ℕ => Real.logb 2 (x n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (y n) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (plus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2+δ))) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (minus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2-δ))) ∧
      ∀ n, Nonempty (IntegralCrossing (x n) (y n) (plus n) (minus n)) := by
  obtain ⟨hx, hy, hr⟩ := shiftedCrossing_rates t u δ ht hu hlo hhi
  refine ⟨_, _, crossingFactorBound t u δ true, crossingFactorBound t u δ false,
    hx, hy, hr true, hr false, ?_⟩
  intro n
  simpa only [crossingFactorBound, Bool.false_eq_true, ↓reduceIte, add_comm
    (crossingEnergy t n : ℤ) (crossingEnergy u n : ℤ)] using
      integral_shifted_crossing (crossingEnergy t n) (crossingEnergy u n) (crossingShift δ n)

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CrossingPlacement
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped BigOperators

variable {x y plus minus : ℕ} {J k : Type*}

/-- The chosen integral crossing factors sum to the product of the two
Kronecker deltas in any coefficient ring. -/
theorem plusArray_add_minusArray [Ring k] (f : IntegralCrossing x y plus minus)
    (z : (r : Terminal) → terminalBasis x y r) :
    plusArray k f z + minusArray k f z =
      (if (z (.inl false) : Fin x) = z (.inl true) then 1 else 0) *
      (if (z (.inr false) : Fin y) = z (.inr true) then 1 else 0) := by
  simpa only [plusArray, minusArray, map_add, map_mul, map_sum, apply_ite (Int.castRingHom k),
    map_one, map_zero, Int.coe_castRingHom] using congrArg (Int.castRingHom k)
    (f.identity (z (.inl false)) (z (.inl true)) (z (.inr false)) (z (.inr true)))

variable [Fintype J] [CommRing k]

/-- The direct sum of the two placed ordinary summands locally restricts to
the two-wire tensor. This covers arbitrary coincidences among all terminals. -/
theorem placed_crossing_restricts (p : Terminal → J) (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (placedTensor p (terminalBasis x y) (plusArray k f))
      (placedTensor p (terminalBasis x y) (minusArray k f))) (terminalWires p x y) := by
  let P := placedTensor p (terminalBasis x y) (plusArray k f)
  let M := placedTensor p (terminalBasis x y) (minusArray k f)
  apply (directSum_restricts_add P.coeff M.coeff).trans
  apply (restricts_of_reindex (fun j => terminalEquiv p x y j) _).1
  intro z
  let coords : (r : Terminal) → terminalBasis x y r :=
    fun r => terminalEquiv p x y (p r) (z (p r)) r rfl
  change (terminalWires p x y).coeff z = plusArray k f coords + minusArray k f coords
  rw [plusArray_add_minusArray]
  have hxPlus : coords (.inl false) = (z (p (.inl false))).1.1 rfl := rfl
  have hxMinus : coords (.inl true) = (z (p (.inl true))).1.2 rfl := rfl
  have hyPlus : coords (.inr false) = (z (p (.inr false))).2.1 rfl := rfl
  have hyMinus : coords (.inr true) = (z (p (.inr true))).2.2 rfl := rfl
  simp only [terminalWires, tensorProduct, wire, hxPlus, hxMinus, hyPlus, hyMinus]
  split_ifs <;> simp_all

/-- Realize the two shifted factors at independently placed pairs of centers.
A local restriction of the direct sum of the two wire networks gives the two
original identity wires at the four terminals. -/
theorem crossingNetworks_restricts (p : Terminal → J) (centerPlus centerMinus : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (crossingNetwork p centerPlus false x y plus)
      (crossingNetwork p centerMinus true x y minus)) (terminalWires (k := k) p x y) := by
  apply Restricts.trans _ (placed_crossing_restricts p f)
  apply directSum_restricts
  · exact cutFactorization_restricts p (cutSide false) centerPlus (terminalBasis x y) (Fin plus)
      (fun z a => (f.leftPlus a (z (.inl false) rfl) (z (.inr false) rfl) : k))
      (fun z a => (f.rightPlus a (z (.inl true) rfl) (z (.inr true) rfl) : k))
  · exact cutFactorization_restricts p (cutSide true) centerMinus (terminalBasis x y) (Fin minus)
      (fun z a => (f.leftMinus a (z (.inl false) rfl) (z (.inr true) rfl) : k))
      (fun z a => (f.rightMinus a (z (.inl true) rfl) (z (.inr false) rfl) : k))

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SplitWires
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

/-- Embedding an old wire preserves both endpoint bases and adds a trivial
factor at the center. This identifies old and enlarged wire values. -/
theorem embedOld_wire_mutual [Fintype J] (a b : J) (I : Type) [Fintype I] :
    Restricts (embedOld (wire (k := k) a b I)) (wire (some a) (some b) I) ∧
      Restricts (wire (k := k) (some a) (some b) I) (embedOld (wire a b I)) := by
  let e (j : Option J) :
      (wire (k := k) (some a) (some b) I).Basis j ≃ (embedOld (wire (k := k) a b I)).Basis j :=
    match j with
    | none =>
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ ((fun h ↦ nomatch h), fun h ↦ nomatch h)
        left_inv := fun z ↦ by apply Prod.ext <;> funext h <;> cases h
        right_inv := fun _ ↦ rfl }
    | some j =>
      { toFun := fun z ↦ (fun h ↦ z.1 (congrArg some h), fun h ↦ z.2 (congrArg some h))
        invFun := fun z ↦ (fun h ↦ z.1 (Option.some.inj h), fun h ↦ z.2 (Option.some.inj h))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro x
  rfl

section Field

variable {k : Type u} [Field k]

namespace SpectralPoint

variable [Fintype J]
variable (F : SpectralPoint k J)

/-- An extension on all old tensors restricts to the original wire pseudometric
at every pair of old parties. -/
theorem wireDistance_extension (H : SpectralPoint k (Option J))
    (extendsOld : ∀ T, H.value (embedOld T) = F.value T) (a b : J) :
    H.wireDistance (some a) (some b) = F.wireDistance a b := by
  apply congrArg (fun z : NNReal ↦ Real.log (z : ℝ) / Real.log 2)
  exact (H.value_eq_of_mutual (embedOld_wire_mutual a b (Fin 2))).symm.trans (extendsOld _)

end SpectralPoint

namespace RestrictionClass

variable [Fintype J]

end RestrictionClass

end Field

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifWirePowers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} {E : Type} [Field k] [Fintype J] [Fintype E]

private theorem multiply_indicators {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : R ↔ P ∧ Q) :
    (if P then (1 : k) else 0) * (if Q then 1 else 0) = (if R then 1 else 0) := by
  split_ifs <;> simp_all

/-- Adding widths pointwise amounts to taking the tensor product. -/
theorem binaryNetworkClass_add (a b : E → J) (w u : E → ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ w e + u e) =
      binaryNetworkClass a b w * binaryNetworkClass a b u := by
  classical
  let f (e : E) : Fin (2 ^ w e) × Fin (2 ^ u e) ≃ Fin (2 ^ (w e + u e)) :=
    finProdFinEquiv.trans (finCongr (pow_add 2 (w e) (u e)).symm)
  apply (ofTensor_eq_iff _ _).2
  apply restricts_of_reindex (joinBasis (k := k) a b f)
  intro x
  simp only [tensorProduct, wireNetwork, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have h : ((joinBasis (k := k) a b f (a e)) (x (a e))).1 e rfl =
      ((joinBasis (k := k) a b f (b e)) (x (b e))).2 e rfl ↔
      (x (a e)).1.1 e rfl = (x (b e)).1.2 e rfl ∧ (x (a e)).2.1 e rfl = (x (b e)).2.2 e rfl := by
    change f e (_, _) = f e (_, _) ↔ _
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  exact @multiply_indicators k _ _ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
    (Classical.propDecidable _) h

/-- Width zero gives the tensor unit. -/
theorem binaryNetworkClass_zero (a b : E → J) :
    binaryNetworkClass (k := k) a b (fun _ ↦ 0) = 1 := by
  classical
  change ofTensor (wireNetwork (k := k) a b (fun _ ↦ Fin 1)) = ofTensor unit
  apply (ofTensor_eq_iff _ _).2
  let f (j : J) : PUnit ≃ ((e : E) → j = a e → Fin 1) × ((e : E) → j = b e → Fin 1) :=
    { toFun := fun _ ↦ edgeAssignment a b (I := fun _ ↦ Fin 1) (fun _ ↦ 0) j
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  apply restricts_of_reindex f
  intro x
  symm
  apply Finset.prod_eq_one
  intro e _
  exact ite_eq_left (Subsingleton.elim _ _)

variable [Nonempty J]

/-- Repeating all edge widths `n` times gives the `n`th power of the class. -/
theorem binaryNetworkClass_pow (a b : E → J) (w : E → ℕ) (n : ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ n * w e) = binaryNetworkClass a b w ^ n := by
  induction n with
  | zero => simp [binaryNetworkClass_zero]
  | succ n ih => simp only [Nat.succ_mul, binaryNetworkClass_add, ih, pow_succ]

/-- The widths accumulated by a finite family of motifs give the product
of the corresponding restriction classes. -/
theorem binaryNetworkClass_sum {ι : Type*} (a b : E → J) (S : Finset ι) (ws : ι → E → ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ ∑ i ∈ S, ws i e) =
      ∏ i ∈ S, binaryNetworkClass a b (ws i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [binaryNetworkClass_zero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi, binaryNetworkClass_add, ih]

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeEnergy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.SpectralGeometry

private theorem sum_translate {a : ℕ} (f : Vertex a → ℝ) (u : Vertex a) :
    (∑ x, f (x + u)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight u) f

variable {X : Type*} [PseudoMetricSpace X]

/-- Adding two displacements increases their squared-distance sum by at most
the sum of their individual squared-distance sums. -/
theorem energy_add_le {a : ℕ} (hc : HasCATZeroSegments X) (f : Vertex a → X)
    (u v : Vertex a) : energy f (u + v) ≤ energy f u + energy f v := by
  let D (x y : Vertex a) := dist (f x) (f y) ^ 2
  have hsym x y : D x y = D y x := by simp only [D, dist_comm (f x) (f y)]
  have cancel (x y : Vertex a) : x + y + y = x := by
    ext i; exact CharTwo.add_cancel_right (R := ZMod 2) _ _
  have trans (w u : Vertex a) :
      (∑ x, D (x + w) (x + w + u)) = energy f u :=
    sum_translate (fun x ↦ D x (x + u)) w
  have diag (x : Vertex a) : x + u + (u + v) = x + v := by rw [← add_assoc, cancel]
  have opp (x : Vertex a) : D (x + u + v) (x + v) = D (x + v) (x + v + u) := by
    rw [hsym]; congr 1; abel
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦
    quadrilateral_sq hc (f x) (f (x + u)) (f (x + u + v)) (f (x + v)))
  change (∑ x, (D x (x + u + v) + D (x + u) (x + v))) ≤
    ∑ x, (D x (x + u) + D (x + u) (x + u + v) + D (x + u + v) (x + v) + D (x + v) x) at h
  simp only [Finset.sum_add_distrib, opp, trans] at h
  have hdiag : (∑ x, D (x + u) (x + v)) = energy f (u + v) := by
    simpa only [diag] using trans u (u + v)
  have side : (∑ x, D (x + v) x) = energy f v := by
    exact Finset.sum_congr rfl (fun x _ ↦ hsym (x + v) x)
  rw [hdiag, side] at h
  simp only [add_assoc] at h
  change energy f (u + v) + energy f (u + v) ≤
    energy f u + (energy f v + (energy f u + energy f v)) at h
  linarith

/-- Full antipodal energy is bounded by the sum of the coordinate energies. -/
theorem energy_antipode_le {a : ℕ} (hc : HasCATZeroSegments X) (f : Vertex a → X) :
    energy f 1 ≤ ∑ i : Fin a, energy f (step i) := by
  classical
  have bound (s : Finset (Fin a)) :
      energy f (∑ i ∈ s, step i) ≤ ∑ i ∈ s, energy f (step i) := by
    induction s using Finset.induction_on with
    | empty => simp [energy]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (energy_add_le hc f _ _).trans (add_le_add_right ih _)
  have hs : (∑ i : Fin a, step i) = 1 := by
    change (∑ i : Fin a, Pi.single i ((1 : Vertex a) i)) = (1 : Vertex a)
    exact Finset.univ_sum_single 1
  exact hs ▸ bound Finset.univ

private theorem cons_flip {n : ℕ} (z : ZMod 2) (x : Vertex n) :
    Fin.cons z x + (1 : Vertex (n+1)) = Fin.cons (z+1) (x+1) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

private theorem sum_half {n : ℕ} (f : Vertex (n + 1) → X) :
    energy f 1 = 2 * ∑ x : Vertex n, dist (f (start x)) (f (stop x)) ^ 2 := by
  unfold energy
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ ZMod 2)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ i : Fin 2, ∑ x : Vertex n, dist (f (Fin.cons (i : ZMod 2) x))
    (f (Fin.cons (i : ZMod 2) x + 1)) ^ 2) = _
  rw [Fin.sum_univ_two]
  have flip (x : Vertex n) : dist (f (Fin.cons (1 : ZMod 2) x))
      (f (Fin.cons (1 : ZMod 2) x + 1)) =
      dist (f (start (x+1))) (f (stop (x+1))) := by
    have hx : x + 1 + 1 = x := by ext i; exact CharTwo.add_cancel_right (R := ZMod 2) _ _
    simp only [start, stop, cons_flip, zero_add, hx, CharTwo.add_self_eq_zero]
    exact dist_comm _ _
  change (∑ x : Vertex n, dist (f (start x)) (f (stop x)) ^ 2) +
    (∑ x : Vertex n, dist (f (Fin.cons 1 x)) (f (Fin.cons 1 x + 1)) ^ 2) = _
  simp_rw [flip]
  rw [sum_translate (fun x ↦ dist (f (start x)) (f (stop x)) ^ 2) 1]
  ring

/-- The cost of the `2^n` undirected antipodal pairs in dimension `n+1` is at most
`2^n * sqrt (n+1)` times an upper bound for the cost of each cube edge. -/
theorem antipodal_distance_le (n : ℕ) (hc : HasCATZeroSegments X)
    (f : Vertex (n + 1) → X) {m : ℝ} (hm : 0 ≤ m)
    (he : ∀ x i, dist (f x) (f (x + step i)) ≤ m) :
    (∑ x : Vertex n, dist (f (start x)) (f (stop x))) ≤
      2 ^ n * Real.sqrt (n+1) * m := by
  have count (k : ℕ) : Fintype.card (Vertex k) = 2 ^ k := by
    simp [Vertex, ZMod.card]
  have bound (i : Fin (n+1)) : energy f (step i) ≤ 2^(n+1) * m^2 := by
    calc
      _ ≤ ∑ _x : Vertex (n+1), m^2 :=
        Finset.sum_le_sum fun x _ ↦ (sq_le_sq₀ dist_nonneg hm).mpr (he x i)
      _ = _ := by simp [count]
  have henergy := (energy_antipode_le hc f).trans (Finset.sum_le_sum (fun i _ ↦ bound i))
  rw [sum_half] at henergy
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) n] at henergy
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Vertex n ↦ (1 : ℝ)) (fun x ↦ dist (f (start x)) (f (stop x)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcauchy
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (by positivity)).mp
  calc
    _ ≤ _ := hcauchy
    _ ≤ 2^n * ((n+1) * 2^n * m^2) := by gcongr; linarith only [henergy]
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedExteriorBound
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open ExteriorLevels Lemmata.FockCircuits

/-- The finite, unpowered inequality underlying the relocation estimate in
Lemma A.1. The parties `x`, `a`, and `b` may coincide. -/
theorem value_marked_exterior_bound {k J : Type*} [Field k] [Fintype J]
    (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)] {Q h : ℕ}
    (hh : 1 ≤ h) (hQ : h < Q) (x a b : J) (T : ((j : J) → B j) → Fin Q → k) :
    (F.value (marked B (Fin Q) x T) : ℝ) * (Q.choose h : ℝ) ^ F.wireDistance a b ≤
      F.value (marked B (Fin Q) b T) * (Q.choose h : ℝ) ^ F.wireDistance a x *
        (Q.choose (h + 1) : ℝ) ^ F.wireDistance x b +
      F.value (marked B (Fin Q) a T) * (Q.choose (h - 1) : ℝ) ^ F.wireDistance a x *
        (Q.choose h : ℝ) ^ F.wireDistance x b := by
  classical
  have : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  have level_nonempty (r : ℕ) (hr : r ≤ Q) : Nonempty (Level Q r) :=
    Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos hr)
  have : Nonempty (Level Q h) := level_nonempty h hQ.le
  have : Nonempty (Level Q (h + 1)) := level_nonempty _ hQ
  have : Nonempty (Level Q (h - 1)) := level_nonempty _ (by omega)
  let createUp (i : Fin Q) (α : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.create ℤ i) z α
  let contractDown (j : Fin Q) (β : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.contract ℤ j) β z
  let contractLow (j : Fin Q) (α : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.contract ℤ j) z α
  let createBack (i : Fin Q) (β : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.create ℤ i) β z
  let P i j β α := ∑ z, createUp i α z * contractDown j β z
  let M i j β α := ∑ z, contractLow j α z * createBack i β z
  have hcar (i j : Fin Q) (β α : Level Q h) : P i j β α + M i j β α =
      if i = j ∧ β = α then 1 else 0 := by
    simpa only [P, M, createUp, contractDown, contractLow, createBack, mul_comm] using
      int_matrix_car k i j β α
  have hsplit := NNReal.coe_le_coe.mpr
    (value_marked_wire_le_split F B (Fin Q) (Level Q h) x a b T P M (fun i j β α ↦ by
      by_cases he : i = j ∧ β = α <;> simpa only [he, ite_true, ite_false] using hcar i j β α))
  rw [NNReal.coe_mul, NNReal.coe_add, F.value_wire_equiv a b (Fintype.equivFin (Level Q h)),
    F.value_wire_eq_rpow a b Fintype.card_pos, card_level] at hsplit
  have hp := F.value_splitMarkedTerm_le_plus B (Fin Q) (Level Q h) (Level Q (h + 1))
    x a b b T P createUp contractDown (fun _ _ _ _ ↦ rfl)
  have hm := F.value_splitMarkedTerm_le_minus B (Fin Q) (Level Q h) (Level Q (h - 1))
    x a b a T M contractLow createBack (fun _ _ _ _ ↦ rfl)
  simpa only [card_level, F.wireDistance_self, F.wireDistance_comm b x, Real.rpow_zero,
    one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hsplit.trans (add_le_add hp hm)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralMidpointToCAT
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open scoped unitInterval
open VPVNP.SpectralGeometry

/-- A continuous midpoint-convex function vanishing at both ends of the unit interval is
nonpositive on the whole interval. -/
private theorem nonpos_of_midpoint_convex {f : I → ℝ} (hf : Continuous f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hm : ∀ s m t : I, (m : ℝ) = ((s : ℝ) + t)/2 → 2 * f m ≤ f s + f t) :
    ∀ t, f t ≤ 0 := by
  obtain ⟨m, _, hmMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hmax := isMaxOn_univ_iff.mp hmMax
  have hnonpos : f m ≤ 0 := by
    by_cases h : (m : ℝ) ≤ 1/2
    · let r : I := ⟨2 * (m : ℝ), mul_nonneg (by norm_num) m.property.1, by linarith⟩
      have hr := hm 0 m r (by change (m : ℝ) = (0 + 2*(m:ℝ))/2; ring)
      linarith only [hr, h₀, hmax r]
    · let l : I := ⟨2*(m:ℝ)-1, by linarith, by linarith [m.property.2]⟩
      have hl := hm l m 1 (by change (m : ℝ) = (2*(m:ℝ)-1+1)/2; ring)
      linarith only [hl, h₁, hmax l]
  exact fun t ↦ (hmax t).trans hnonpos

variable {X : Type*} [MetricSpace X]

/-- The squared midpoint comparison (4.1) implies the full CAT(0) inequality (4.2). -/
theorem hasCATZeroSegments_of_midpoint (hf : HasFractions X) (hT : FractionTransport X)
    (hm : ∀ x y z m : X, AtFraction x y (1/2) m →
      2 * dist z m ^ 2 + (1/2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2) :
    HasCATZeroSegments X := by
  intro a b t ht ht'
  have hfrac (x y : X) (s : I) : ∃! w, AtFraction x y (s : ℝ) w := by
    obtain ⟨w, hw⟩ := hf x y s s.property.1 s.property.2
    exact ⟨w, hw, fun u hu ↦ atFraction_unique hT s.property.1 s.property.2 hu hw⟩
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment hfrac a b
  let u : I := ⟨t, ht, ht'⟩
  refine ⟨g u, fun z ↦ ?_⟩
  let f (s : I) := dist z (g s)^2 - ((1-(s:ℝ)) * dist z a^2 + s * dist z b^2 -
    s * (1-s) * dist a b^2)
  have hcg := continuous_of_constantSpeed a b hg
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have h₀ : f 0 = 0 := by simp [f, hg₀]
  have h₁ : f 1 = 0 := by simp [f, hg₁]
  apply sub_nonpos.mp (nonpos_of_midpoint_convex hcf h₀ h₁ ?_ u)
  intro s m v hmid
  have hgm : AtFraction (g s) (g v) (1/2) (g m) := by
    constructor
    · rw [hg, hg, hmid, show (s:ℝ) - ((s:ℝ)+v)/2 = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
    · rw [hg, hg, hmid, show ((s:ℝ)+v)/2 - v = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
  have h := hm _ _ z _ hgm
  rw [hg, mul_pow, sq_abs] at h
  dsimp only [f]
  rw [hmid]
  linarith only [h]

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CrossingSpectralBound
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped NNReal

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)
variable {x y plus minus : ℕ}

/-- The sum of the spectral values of the two cut networks bounds the value
of the original wires, including when some of the wire dimensions vanish. -/
theorem crossing_value_le (p : Terminal → J) (cp cm : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    F.value (terminalWires p x y) ≤ F.value (crossingNetwork p cp false x y plus) +
      F.value (crossingNetwork p cm true x y minus) :=
  (F.monotone (crossingNetworks_restricts p cp cm f)).trans_eq (F.value_directSum _ _)

private theorem card_fin_instance (n : ℕ) (inst : Fintype (Fin n)) :
    @Fintype.card (Fin n) inst = n := by
  exact (@Fintype.card_congr _ _ inst (Fin.fintype n) (Equiv.refl _)).trans (Fintype.card_fin n)

/-- The four terminal wires and one rank wire give the cost of either cut.
Reversing the second wire exchanges its assignments to the two centers. -/
theorem crossingNetwork_value (p : Terminal → J) (c : Bool → J) (flipY : Bool) {rank : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < rank) :
    (F.value (crossingNetwork p c flipY x y rank) : ℝ) =
      (x : ℝ) ^ (F.wireDistance (p (.inl false)) (c false) +
        F.wireDistance (p (.inl true)) (c true)) *
      (y : ℝ) ^ (F.wireDistance (p (.inr flipY)) (c false) +
        F.wireDistance (p (.inr (!flipY))) (c true)) *
      (rank : ℝ) ^ F.wireDistance (c false) (c true) := by
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have hy' : 0 < (y : ℝ) := Nat.cast_pos.mpr hy
  let dims : Option Terminal → ℕ
    | none => rank
    | some (.inl _) => x
    | some (.inr _) => y
  have hcard (e : Option Terminal) :
      Fintype.card (cutBasis (terminalBasis x y) (Fin rank) e) = dims e := by
    rcases e with _ | (b | b) <;> exact card_fin_instance _ _
  unfold crossingNetwork
  rw [F.value_wireNetwork_eq_prod_rpow]
  · simp only [hcard, Fintype.prod_option, Fintype.prod_sum_type, Fintype.prod_bool]
    cases flipY <;>
      simp only [dims, cutSource, cutTarget, cutSide, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Real.rpow_add hx', Real.rpow_add hy'] <;> ring
  · intro e
    rw [hcard]
    rcases e with _ | (b | b)
    · exact hr
    · exact hx
    · exact hy

/-- The spectral inequality used in the proof of norm rigidity. Both pairs
of centers and all four terminals may occupy arbitrary, even coincident,
parties at the same spectral point. The cut ranks need not agree. -/
theorem crossing_spectral_inequality (p : Terminal → J) (cp cm : Bool → J)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < plus) (hm : 0 < minus)
    (f : IntegralCrossing x y plus minus) :
    (x : ℝ) ^ F.wireDistance (p (.inl false)) (p (.inl true)) *
      (y : ℝ) ^ F.wireDistance (p (.inr false)) (p (.inr true)) ≤
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cp false) +
      F.wireDistance (p (.inl true)) (cp true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr false)) (cp false) +
      F.wireDistance (p (.inr true)) (cp true)) *
    (plus : ℝ) ^ F.wireDistance (cp false) (cp true) +
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cm false) +
      F.wireDistance (p (.inl true)) (cm true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr true)) (cm false) +
      F.wireDistance (p (.inr false)) (cm true)) *
    (minus : ℝ) ^ F.wireDistance (cm false) (cm true) := by
  have h := NNReal.coe_le_coe.mpr (crossing_value_le F p cp cm f)
  simpa only [terminalWires, F.value_tensorProduct, NNReal.coe_mul, NNReal.coe_add,
    F.value_wire_eq_rpow _ _ hx, F.value_wire_eq_rpow _ _ hy,
    crossingNetwork_value F p cp false hx hy hp, crossingNetwork_value F p cm true hx hy hm,
    Bool.not_true, Bool.not_false] using h

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.NormRigidity
section

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm's derivative at the opposite vector is the opposite functional. -/
theorem norm_deriv_neg {y : E} {g : E →L[ℝ] ℝ} (hg : HasFDerivAt (‖·‖) g y) :
    HasFDerivAt (‖·‖) (-g) (-y) := by
  simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)

private theorem normAlongMotion {x z : E} {f : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) :
    HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => x - ε • z) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_sub x
  simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- A negative derivative at zero forces a decrease for every sufficiently
small positive step, without any derivative assumptions away from zero. -/
theorem eventually_lt_of_deriv_neg {F : ℝ → ℝ} {d : ℝ}
    (hF : HasDerivAt F d 0) (hd : d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < F 0 := by
  filter_upwards [hF.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with ε hε hpos
  have hpos' : 0 < ε := hpos
  simp only [zero_add, smul_eq_mul] at hε
  by_contra! hle
  exact hε.not_ge (mul_nonneg (inv_nonneg.mpr hpos'.le) (sub_nonneg.mpr hle))

/-- A common movement of two endpoints decreases their weighted lengths even
after paying the linear cost for the new segment. -/
theorem weighted_norm_motion {x y : E} {f g : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u b : ℝ} {z : E} (hlt : b * ‖z‖ < (t • f + u • g) z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * b * ‖z‖ < t * ‖x‖ + u * ‖y‖ := by
  have hF := (((normAlongMotion (z := z) hf).const_mul t).add
    ((normAlongMotion (z := z) hg).const_mul u)).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).mul_const ‖z‖)
  have hd : t * (-f z) + u * (-g z) + 1 * b * ‖z‖ < 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul] at hlt
    linarith
  simpa using eventually_lt_of_deriv_neg hF hd

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm derivatives approximate the norm from below in every direction. -/
theorem exists_norm_derivative_approx (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : E) (f : E →L[ℝ] ℝ), HasFDerivAt (‖·‖) f z ∧
      f z = ‖z‖ ∧ ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x := by
  obtain ⟨z, hz, hxz⟩ := (dense_differentiableAt_norm (E := E)).exists_dist_lt x (half_pos hε)
  change DifferentiableAt ℝ (‖·‖) z at hz
  let f := fderiv ℝ (fun v : E => ‖v‖) z
  have hf : ‖f‖ ≤ 1 := NNReal.coe_one ▸
    norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm
  refine ⟨z, f, hz.hasFDerivAt, hz.fderiv_norm_self, hf, ?_⟩
  have hfxz : f z - f x ≤ ‖z - x‖ := calc
    f z - f x = f (z - x) := (map_sub f z x).symm
    _ ≤ ‖f (z - x)‖ := _root_.le_abs_self _
    _ ≤ ‖f‖ * ‖z - x‖ := f.le_opNorm _
    _ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := one_mul _
  have hnxz : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
  rw [norm_sub_rev] at hfxz
  have hfz : f z = ‖z‖ := hz.fderiv_norm_self
  rw [dist_eq_norm] at hxz
  linarith

end

private theorem witness_of_lt_norm (F : E →L[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c) (hF : c < ‖F‖) :
    ∃ z : E, c * ‖z‖ < F z := by
  by_contra! hall
  apply (not_lt_of_ge (F.opNorm_le_bound hc ?_)) hF
  intro z
  rw [Real.norm_eq_abs, abs_le]
  have hn := hall (-z)
  rw [map_neg, norm_neg] at hn
  exact ⟨by linarith, hall z⟩

private theorem choose_displacement {S A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hA₂ : A^2 ≤ 2*S) (hB₂ : B^2 ≤ 2*S)
    (hbad : 2*S < A^2 + B^2) :
    ∃ δ : ℝ, -S < δ ∧ δ < S ∧ Real.sqrt (S+δ) < A ∧ Real.sqrt (S-δ) < B := by
  let δ := (A^2 - B^2) / 2
  have h₁ : -S < δ := by dsimp [δ]; linarith
  have h₂ : δ < S := by dsimp [δ]; linarith
  refine ⟨δ, h₁, h₂, ?_, ?_⟩
  · apply (Real.sqrt_lt' (by nlinarith : 0 < A)).mpr
    dsimp [δ]
    linarith
  · apply (Real.sqrt_lt' (by nlinarith : 0 < B)).mpr
    dsimp [δ]
    linarith

private theorem norm_smul_le_scalar (f : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (hf : ‖f‖ ≤ 1) :
    ‖t • f‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa using (mul_le_mul_of_nonneg_left hf ht)

/-- A strict failure of the dual norm inequality yields simultaneous strict descent
directions for the two crossing costs. -/
theorem crossing_descent_directions (f g : E →L[ℝ] ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hbad : 2 * (t^2 + u^2) < ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2) :
    ∃ (δ : ℝ) (zp zm : E), -(t^2+u^2) < δ ∧ δ < t^2+u^2 ∧
      Real.sqrt (t^2+u^2+δ)*‖zp‖ < (t • f + u • g) zp ∧
      Real.sqrt (t^2+u^2-δ)*‖zm‖ < (t • f - u • g) zm := by
  have hn := add_le_add (norm_smul_le_scalar f ht.le hf) (norm_smul_le_scalar g hu.le hg)
  have hquad : (t+u)^2 ≤ 2*(t^2+u^2) := by nlinarith only [sq_nonneg (t-u)]
  have hplus : ‖t • f + u • g‖ ≤ t+u := (norm_add_le _ _).trans hn
  have hminus : ‖t • f - u • g‖ ≤ t+u := (norm_sub_le _ _).trans hn
  obtain ⟨δ, hδl, hδr, hp, hm⟩ := choose_displacement (norm_nonneg _) (norm_nonneg _)
    ((pow_le_pow_left₀ (norm_nonneg _) hplus 2).trans hquad)
    ((pow_le_pow_left₀ (norm_nonneg _) hminus 2).trans hquad) hbad
  obtain ⟨zp, hzp⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hp
  obtain ⟨zm, hzm⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hm
  exact ⟨δ, zp, zm, hδl, hδr, hzp, hzm⟩

/-- A placement satisfying the crossing inequality forces the dual quadratic
estimate on any two derivatives of the norm, as in equation (3.1). -/
theorem dual_bound_of_placement (hp : CrossingPlacement E) (x y : E)
    (f g : E →L[ℝ] ℝ) (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2 ≤ 2 * (t^2 + u^2) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar g hu hg') 2
    simpa only [zero_smul, zero_add, zero_sub, norm_neg, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  rcases hu.eq_or_lt with h | hu
  · subst u
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar f ht.le hf') 2
    simpa only [zero_smul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  by_contra! hbad
  obtain ⟨δ, zp, zm, hδl, hδr, hz, hw⟩ := crossing_descent_directions f g ht hu hf' hg' hbad
  have hw' : √(t^2 + u^2 - δ) * ‖zm‖ < (t • f + u • (-g)) zm := by
    simpa [sub_eq_add_neg] using hw
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hplus, hminus⟩ :=
    (hnear.and ((weighted_norm_motion hf hg hz).and
      (weighted_norm_motion hf (norm_deriv_neg hg) hw'))).exists
  have hpos : 0 < ε := hε
  have hplacement := hp x y (ε • zp) (ε • zm) t u δ ht hu hδl hδr
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hplacement
  rw [norm_neg] at hminus
  rw [le_max_iff] at hplacement
  rcases hplacement with h | h <;> linarith

section

private theorem eval_le_squares (f : E →L[ℝ] ℝ) (x : E) :
    f x ≤ ‖f‖ ^ 2 / 4 + ‖x‖ ^ 2 := by
  have h := (le_abs_self (f x)).trans (f.le_opNorm x)
  nlinarith only [h, sq_nonneg (‖f‖ - 2 * ‖x‖)]

variable (D : Set (E →L[ℝ] ℝ))
    (hD : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ f ∈ D, ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x)
    (hdual : ∀ f ∈ D, ∀ g ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))

include hD hdual in
/-- The two dual combinations bound the weighted evaluations at `a + b` and `a - b`.
Approximate support functionals then give the upper half of the parallelogram law. -/
theorem parallelogram_le_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let t := ‖a + b‖
  let u := ‖a - b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  change t ^ 2 + u ^ 2 ≤ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (2 * (t + u) + 1)
  have hpos : 0 < 2 * (t + u) + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  have hscale : δ * (2 * (t + u) + 1) = ε := div_mul_cancel₀ ε hpos.ne'
  obtain ⟨f, hf, _, hfx⟩ := hD (a + b) δ hδ
  obtain ⟨g, hg, _, hgy⟩ := hD (a - b) δ hδ
  change t - δ ≤ f (a + b) at hfx
  change u - δ ≤ g (a - b) at hgy
  have happrox := add_le_add (mul_le_mul_of_nonneg_left hfx ht)
    (mul_le_mul_of_nonneg_left hgy hu)
  have heval := add_le_add (eval_le_squares (t • f + u • g) a)
    (eval_le_squares (t • f - u • g) b)
  simp only [map_add, map_sub] at happrox
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul] at heval
  linarith only [happrox, heval, hdual f hf g hg t u ht hu, hscale, hδ]

include hD hdual in
/-- Applying the upper parallelogram estimate to the sum and difference gives equality. -/
theorem parallelogram_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply le_antisymm (parallelogram_le_of_dual_bound D hD hdual a b)
  have h := parallelogram_le_of_dual_bound D hD hdual (a + b) (a - b)
  have ha : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
  have hb : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
  rw [ha, hb, norm_smul, norm_smul] at h
  norm_num at h
  linarith only [h]

include hD hdual in
/-- The real norm comes from an inner product whenever its approximate support
functionals satisfy the dual estimate (3.1). -/
theorem innerProduct_of_dual_bound : Nonempty (InnerProductSpace ℝ E) := by
  exact ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ by
    simpa only [sq] using parallelogram_of_dual_bound D hD hdual a b⟩

end

/-- The geometric implication of Lemma 3.2. In a finite-dimensional real
space the two crossing placement costs force the given norm to be Euclidean. -/
theorem innerProduct_of_placement [FiniteDimensional ℝ E] (hp : CrossingPlacement E) :
    Nonempty (InnerProductSpace ℝ E) := by
  let D : Set (E →L[ℝ] ℝ) := {f | ‖f‖ ≤ 1 ∧ ∃ x, HasFDerivAt (‖·‖) f x}
  apply innerProduct_of_dual_bound D
  · intro v ε hε
    obtain ⟨z, f, hz, _, hf, hv⟩ := exists_norm_derivative_approx v hε
    exact ⟨f, ⟨hf, z, hz⟩, hf, hv⟩
  · rintro f ⟨hf, x, hx⟩ g ⟨hg, y, hy⟩ t u ht hu
    exact dual_bound_of_placement hp x y f g hx hy hf hg ht hu

/-- The cost of adding two tensor summands contributes at most one bit beyond
the larger base-two exponent. -/
theorem exponent_le_max_add_one {A P Q : ℝ}
    (h : (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q) : A ≤ max P Q + 1 := by
  apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
  calc
    (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q := h
    _ ≤ (2 : ℝ)^(max P Q) + (2 : ℝ)^(max P Q) := add_le_add
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_left P Q))
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_right P Q))
    _ = (2 : ℝ)^(max P Q + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring

/-- For two exponentially scaled wire costs, subadditivity implies that the
target rate is bounded by the larger limiting cost. -/
theorem limit_le_max_of_two_powers {A P Q : ℕ → ℝ} {a p q : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hP : Tendsto P atTop (𝓝 p)) (hQ : Tendsto Q atTop (𝓝 q))
    (h : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ) * A n) ≤
      (2 : ℝ)^((n : ℝ) * P n) + (2 : ℝ)^((n : ℝ) * Q n)) : a ≤ max p q := by
  have hlim : Tendsto (fun n : ℕ => max (P n) (Q n) + 1 / n) atTop (𝓝 (max p q)) := by
    simpa using (hP.max hQ).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply le_of_tendsto_of_tendsto hA hlim
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hbound := exponent_le_max_add_one hn
  rw [← mul_max_of_nonneg _ _ hn'.le] at hbound
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_one_div_cancel hn'.ne']

private theorem pow_scaled_log_rate {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) (c : ℝ) :
    (2 : ℝ)^((n : ℝ) * (c * (Real.logb 2 d / n))) = d^c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * (c * (Real.logb 2 d / n)) = Real.logb 2 d * c by field_simp]
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- The four-terminal wire inequality at a common realization scale. The
two original wires have terminal-to-terminal lengths `2*x0` and `2*y0`. In each placement
the terminal links have lengths `xp,yp` or `xm,ym` and the two centers have
distances `2*ep` and `2*em`. The two crossing ranks may have different exponential rates. -/
theorem crossingPlacement_cost_limit {X Y Rplus Rminus : ℕ → ℕ}
    {t u rp rm σ x0 y0 ep em xp yp xm ym : ℝ} (hσ : 0 < σ)
    (hX : Tendsto (fun n : ℕ => Real.logb 2 (X n) / n) atTop (𝓝 t))
    (hY : Tendsto (fun n : ℕ => Real.logb 2 (Y n) / n) atTop (𝓝 u))
    (hp : Tendsto (fun n : ℕ => Real.logb 2 (Rplus n) / n) atTop (𝓝 rp))
    (hm : Tendsto (fun n : ℕ => Real.logb 2 (Rminus n) / n) atTop (𝓝 rm))
    (hpos : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Rplus n ∧ 0 < Rminus n)
    (hcost : ∀ᶠ n in atTop,
      (X n : ℝ)^(2*σ*x0) * (Y n : ℝ)^(2*σ*y0) ≤
      (X n : ℝ)^(2*σ*xp) * (Y n : ℝ)^(2*σ*yp) * (Rplus n : ℝ)^(2*σ*ep) +
      (X n : ℝ)^(2*σ*xm) * (Y n : ℝ)^(2*σ*ym) * (Rminus n : ℝ)^(2*σ*em)) :
    t * x0 + u * y0 ≤ max (t * xp + u * yp + ep * rp) (t * xm + u * ym + em * rm) := by
  have bound := limit_le_max_of_two_powers
    ((hX.const_mul (2*σ*x0)).add (hY.const_mul (2*σ*y0)))
    (((hX.const_mul (2*σ*xp)).add (hY.const_mul (2*σ*yp))).add (hp.const_mul (2*σ*ep)))
    (((hX.const_mul (2*σ*xm)).add (hY.const_mul (2*σ*ym))).add (hm.const_mul (2*σ*em))) (by
      filter_upwards [hpos, hcost, eventually_gt_atTop (0 : ℕ)] with n hn hc hnpos
      obtain ⟨hx, hy, hplus, hminus⟩ := hn
      have hx' : 0 < (X n : ℝ) := by exact_mod_cast hx
      have hy' : 0 < (Y n : ℝ) := by exact_mod_cast hy
      have hp' : 0 < (Rplus n : ℝ) := by exact_mod_cast hplus
      have hm' : 0 < (Rminus n : ℝ) := by exact_mod_cast hminus
      simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, mul_add,
        Real.rpow_add (show (0 : ℝ) < 2 by norm_num), pow_scaled_log_rate hnpos hx',
        pow_scaled_log_rate hnpos hy', pow_scaled_log_rate hnpos hp', pow_scaled_log_rate hnpos hm']
        using hc)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*σ by positivity)).mp
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 2*σ by positivity)]
  ring_nf at bound ⊢
  exact bound

private theorem eventually_pos_of_log_rate {D : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hD : Tendsto (fun n : ℕ => Real.logb 2 (D n) / n) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [hD.eventually_const_lt hd] with n hn
  by_contra! h
  rw [Nat.le_zero.mp h] at hn
  simp at hn

omit [NormedSpace ℝ E] in
/-- Theorem 3.1 turns the finite wire-cost inequality at one common realization
scale into the two geometric placement costs of Lemma 3.2. -/
theorem crossingPlacement_of_finiteCosts
    (hcost : ∀ x y zp zm : E, ∃ σ : ℝ, 0 < σ ∧ FiniteCrossingCost x y zp zm σ) :
    CrossingPlacement E := by
  intro x y zp zm t u δ ht hu hδl hδr
  obtain ⟨σ, hσ, hwire⟩ := hcost x y zp zm
  obtain ⟨X, Y, P, M, hX, hY, hP, hM, hfactors⟩ := Crossing.shiftedCrossing t u δ ht hu hδl hδr
  have hpos := (eventually_pos_of_log_rate ht hX).and ((eventually_pos_of_log_rate hu hY).and
    ((eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hP).and
     (eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hM)))
  have h := crossingPlacement_cost_limit (x0 := ‖x‖) (y0 := ‖y‖) (ep := ‖zp‖) (em := ‖zm‖)
    (xp := ‖x-zp‖) (yp := ‖y-zp‖) (xm := ‖x-zm‖) (ym := ‖-y-zm‖) hσ hX hY hP hM hpos (by
      filter_upwards [hpos] with n ⟨hx, hy, hp, hm⟩
      exact hwire hx hy hp hm (hfactors n).some)
  simpa only [mul_comm ‖zp‖, mul_comm ‖zm‖] using h

/-- A translate of one positive rescaling of a finite configuration lies
entirely in any prescribed nonempty open set. -/
theorem exists_homothety_mem {ι : Type*} [Finite ι] (p : ι → E) {U : Set E}
    (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ ∀ i, c + r • p i ∈ U := by
  obtain ⟨c, hc⟩ := hU'
  have hi (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c + r • p i ∈ U := by
    have hcont : Continuous (fun r : ℝ => c + r • p i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun r : ℝ => c + r • p i) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    exact hlim.eventually (hU.mem_nhds hc)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := (hpos.and (eventually_all.mpr hi)).exists
  exact ⟨c, r, hr, hp⟩

/-- A translated positive rescaling multiplies every pair distance by its scale. -/
theorem dist_homothety (c x y : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (c + r • x) (c + r • y) = r * dist x y := by
  simp [dist_smul₀, Real.norm_of_nonneg hr]

private theorem dist_to_neg (x : E) : dist x (-x) = 2 * ‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
  norm_num

/-- From scaled spectral costs on every finite configuration in an open set,
obtain the two placement inequalities on the whole normed space. -/
theorem placement_of_local_costs {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    CrossingPlacement E := by
  apply crossingPlacement_of_finiteCosts
  intro x y zp zm
  let p : Fin 8 → E := ![x, -x, y, -y, zp, -zp, zm, -zm]
  obtain ⟨c, r, hr, hc⟩ := exists_homothety_mem p hU hne
  obtain ⟨σ, hσ, hp⟩ := hcost (fun i => c + r • p i) hc
  refine ⟨σ*r, mul_pos hσ hr, ?_⟩
  intro X Y P M hx hy hP hM factor
  have hh := hp hx hy hP hM factor
  simp only [dist_homothety c _ _ hr.le] at hh
  change (X : ℝ)^(σ*(r*dist x (-x))) * (Y : ℝ)^(σ*(r*dist y (-y))) ≤
    (X : ℝ)^(σ*(r*dist x zp)+σ*(r*dist (-x) (-zp))) *
      (Y : ℝ)^(σ*(r*dist y zp)+σ*(r*dist (-y) (-zp))) * (P : ℝ)^(σ*(r*dist zp (-zp))) +
    (X : ℝ)^(σ*(r*dist x zm)+σ*(r*dist (-x) (-zm))) *
      (Y : ℝ)^(σ*(r*dist (-y) zm)+σ*(r*dist y (-zm))) * (M : ℝ)^(σ*(r*dist zm (-zm))) at hh
  have hflip : dist y (-zm) = dist (-y) zm := by simpa using (dist_neg_neg y (-zm)).symm
  simp only [dist_to_neg, dist_neg_neg, hflip] at hh
  simp only [dist_eq_norm] at hh
  convert hh using 1 <;> ring_nf

/-- A finite-dimensional norm is Euclidean if some nonempty open set satisfies
the two finite crossing costs at a common scale for every eight-point configuration. -/
theorem innerProduct_of_local_costs [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    Nonempty (InnerProductSpace ℝ E) :=
  innerProduct_of_placement (placement_of_local_costs hU hne hcost)

/-- A spectral point bounds the finite cost at any eight labelled tensor parties. -/
theorem eightPointCost_of_spectrum {k J : Type*} [Field k] [Fintype J]
    (F : WireTensor.SpectralPoint k J) (label : Fin 8 → J) :
    EightPointCrossingCost (fun i j => F.wireDistance (label i) (label j)) := by
  intro X Y P M hx hy hp hm f
  let term : Crossing.Terminal → J :=
    Sum.elim (fun b => if b then label 1 else label 0) (fun b => if b then label 3 else label 2)
  let cp := fun b : Bool => if b then label 5 else label 4
  let cm := fun b : Bool => if b then label 7 else label 6
  exact Crossing.crossing_spectral_inequality F term cp cm hx hy hp hm f

end NormRigidity

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralSectorQuadratic
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

universe u

/-- The separation quotient of a finite-dimensional seminormed space inherits an
inner product if its eight-point distances are realizable by spectral wires. -/
theorem exists_normPreserving_map_of_realizable
    {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (k : Type*) [Field k] (p : Seminorm ℝ E)
    (h : ∀ a : Fin 8 → E,
      WireTensor.RealizableUpToScale k (fun i j => p (a i - a j))) :
    ∃ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℝ Q) (f : E →ₗ[ℝ] Q),
      ∀ x, ‖f x‖ = p x := by
  let : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  let Q := SeparationQuotient E
  let f : E →ₗ[ℝ] Q := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hsur : Function.Surjective f := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ Q := FiniteDimensional.of_surjective f hsur
  have hf (x : E) : ‖f x‖ = p x := rfl
  obtain ⟨innerQ⟩ := NormRigidity.innerProduct_of_local_costs (E := Q) isOpen_univ Set.univ_nonempty (by
    intro a _
    choose x hx using fun i => hsur (a i)
    obtain ⟨w⟩ := h x
    refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
    have hd (i j : Fin 8) : w.scale⁻¹ * dist (a i) (a j) =
        w.spectrum.wireDistance (w.label i) (w.label j) := by
      rw [dist_eq_norm, ← hx i, ← hx j, ← map_sub, hf, w.distances,
        inv_mul_cancel_left₀ w.scale_pos.ne']
    simp only [hd]
    intro X Y P M hX hY hP hM factor
    exact NormRigidity.eightPointCost_of_spectrum w.spectrum w.label hX hY hP hM factor)
  exact ⟨Q, inferInstance, innerQ, f, hf⟩

end WireGeometry

namespace SpectralGeometry

open scoped InnerProductSpace
open WireTensor

private theorem realizePlaneGlobally {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) (f : Fin 8 → ℝ × ℝ) :
    RealizableUpToScale k (fun i j => p (f i - f j)) := by
  obtain ⟨c, r, hr, hmem⟩ := NormRigidity.exists_homothety_mem f hU hne
  have hr' := (h (fun i => c + r • f i) hmem).smul (inv_pos.mpr hr)
  simpa only [add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne'] using hr'

private theorem quadratic_of_normPreserving_map (p : Seminorm ℝ (ℝ × ℝ))
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (f : (ℝ × ℝ) →ₗ[ℝ] Q) (h : ∀ x, ‖f x‖ = p x) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  refine ⟨‖f e₁‖ ^ 2, ‖f e₂‖ ^ 2, 2 * ⟪f e₁, f e₂⟫_ℝ, ?_⟩
  intro x
  have hcoord : x = x.1 • e₁ + x.2 • e₂ := by ext <;> simp [e₁, e₂]
  rw [← h, ← real_inner_self_eq_norm_sq, hcoord, map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (f e₂) (f e₁), e₁, e₂, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The square of the pullback seminorm on the coordinate plane of a spectral
sector is a quadratic form. The topology in the open-set hypothesis is the
usual topology of the coordinate plane. -/
theorem sectorSeminorm_quadratic {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  obtain ⟨Q, qnorm, qinner, f, hf⟩ := WireGeometry.exists_normPreserving_map_of_realizable
    k p (realizePlaneGlobally p hU hne h)
  exact quadratic_of_normPreserving_map p f hf

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralTangent
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

theorem tangentFilter_le_atTop : (tangentFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

variable {o : X}

/-- Rescaled distances converge to the distance in the tangent pseudometric. -/
theorem tangent_dist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter (𝓝 (dist a b)) :=
  tangentDist_tendsto a b

theorem tangent_dist_eq_of_tendsto {a b : Tangent o} {v : ℝ}
    (h : Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) atTop (𝓝 v)) :
    dist a b = v :=
  tendsto_nhds_unique (tangent_dist_tendsto a b) (h.mono_left tangentFilter_le_atTop)

/-- A geodesic fraction can be taken independently at each term. -/
theorem tangent_hasFractions (hf : HasFractions X) (o : X) : HasFractions (Tangent o) := by
  intro a b t ht ht'
  choose p hp using fun n ↦ hf (a.point n) (b.point n) t ht ht'
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨C, hC⟩ := bounded_pair a b
  have hbounded (n : ℕ) : tangentScale n * dist o (p n) ≤ A + t*C := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle o (a.point n) (p n)) (tangentScale_pos n).le
    rw [mul_add, (hp n).1, mul_left_comm] at htri
    exact htri.trans (add_le_add (hA n) (mul_le_mul_of_nonneg_left (hC n) ht))
  let q : Tangent o := ⟨p, A+t*C, hbounded⟩
  refine ⟨q, ?_, ?_⟩
  · apply tendsto_nhds_unique (tangent_dist_tendsto a q)
    exact ((tangent_dist_tendsto a b).const_mul t).congr fun n ↦ by simp [q, (hp n).1, mul_left_comm]
  · apply tendsto_nhds_unique (tangent_dist_tendsto q b)
    exact ((tangent_dist_tendsto a b).const_mul (1-t)).congr fun n ↦ by simp [q, (hp n).2, mul_left_comm]

/-- Finite configurations pass to the tangent space by closedness of each
realizable cone. The common positive scale absorbs the rescaling factor. -/
theorem tangent_realizableConfigurations {k : Type*} [Field k]
    (h : RealizableConfigurations k X) (o : X) : RealizableConfigurations k (Tangent o) := by
  intro n p
  apply (WireTensor.RealizableUpToScale.isClosed (k := k) (ι := Fin n)).mem_of_tendsto (f := fun i a b ↦
    tangentScale i * dist ((p a).point i) ((p b).point i)) (b := (tangentFilter : Filter ℕ))
  · exact tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ tangent_dist_tendsto _ _
  · exact Eventually.of_forall fun i ↦ (h n (fun a ↦ (p a).point i)).smul (tangentScale_pos i)

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralTangentRay
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [MetricSpace X]

theorem exists_radialSegment (hf : HasFractions X) (hT : FractionTransport X) (o x : X) :
    Nonempty (RadialSegment o x) := by
  obtain ⟨g, hg0, hg1, hg⟩ := SpectralGeometry.exists_constantSpeedSegment
    (fun a b t ↦ by
      obtain ⟨z, hz⟩ := hf a b t t.property.1 t.property.2
      exact ⟨z, hz, fun w hw ↦ atFraction_unique hT t.property.1 t.property.2 hw hz⟩) o x
  let p (t : ℝ) := if h : t ∈ Icc (0 : ℝ) 1 then g ⟨t,h⟩ else o
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · simpa [p] using hg0
  · simpa [p] using hg1
  · intro r hr s hs
    simpa only [p, dite_eq_left hr, dite_eq_left hs, mul_comm] using hg ⟨r,hr⟩ ⟨s,hs⟩

variable {o x y : X}

private theorem RadialSegment.fraction (a : RadialSegment o x) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 < t) (ht' : t ≤ 1) : AtFraction o (a.path t) (s/t) (a.path s) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs, hst.trans ht'⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.le, ht'⟩
  constructor
  · rw [a.origin_dist _ hs', a.origin_dist _ htI]
    field_simp
  · rw [a.speed s hs' t htI, a.origin_dist _ htI, abs_of_nonpos (sub_nonpos.mpr hst)]
    field_simp
    ring

theorem radial_ratio_mono (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y) :
    MonotoneOn (fun t ↦ dist (a.path t) (b.path t) / t) (Ioc 0 1) := by
  intro s hs t ht hst
  have h := hT (div_nonneg hs.1.le ht.1.le) ((div_le_one ht.1).mpr hst)
    (a.fraction hs.1.le hst ht.1 ht.2) (b.fraction hs.1.le hst ht.1 ht.2)
  rw [dist_self, mul_zero, zero_add] at h
  apply (div_le_iff₀ hs.1).mpr
  exact h.trans_eq (by ring)

theorem radialSlope_le_ratio (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    radialSlope a b ≤ dist (a.path t) (b.path t)/t := by
  apply csInf_le _ (mem_image_of_mem _ ht)
  exact ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ div_nonneg dist_nonneg hs.1.le⟩

theorem radialSlope_le_dist (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b ≤ dist x y := by
  simpa only [a.finish, b.finish, div_one] using
    radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩

private theorem parameter_eventually (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / tangentScale n ∈ Icc 0 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
  exact ⟨div_nonneg hr (tangentScale_pos n).le, (div_le_one (tangentScale_pos n)).mpr
    (by unfold tangentScale; linarith)⟩

/-- The ray inherits the speed of its original segment. -/
theorem tangentRay_speed (a : RadialSegment o x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (tangentRay a r) (tangentRay a s) = dist o x * |r-s| := by
  apply tangent_dist_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [parameter_eventually r hr, parameter_eventually s hs] with n hnr hns
  change _ = tangentScale n * dist (rayValue a r n) (rayValue a s n)
  rw [rayValue, rayValue, ite_eq_left hnr, ite_eq_left hns, a.speed _ hnr _ hns,
    ← sub_div, abs_div, abs_of_pos (tangentScale_pos n)]
  field_simp [(tangentScale_pos n).ne']

/-- The distance between two rays at time `r` is exactly `r` times their
common infinitesimal separation. -/
theorem tangentRay_cross (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y)
    {r : ℝ} (hr : 0 ≤ r) : dist (tangentRay a r) (tangentRay b r) = radialSlope a b * r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · apply tangent_dist_eq_of_tendsto
    simp [tangentRay, rayValue, a.start, b.start]
  let d := dist (tangentRay a r) (tangentRay b r)
  have hd := tangent_dist_tendsto (tangentRay a r) (tangentRay b r)
  let q := fun t ↦ dist (a.path t) (b.path t)/t
  have heq : ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ),
      tangentScale n * dist ((tangentRay a r).point n) ((tangentRay b r).point n) =
      r * q (r / tangentScale n) := by
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n ht
    simp only [tangentRay, rayValue, ite_eq_left ht, q]
    field_simp [hr.ne']
  have hlim : Tendsto (fun n ↦ r * q (r / tangentScale n)) tangentFilter (𝓝 d) := hd.congr' heq
  apply le_antisymm
  · rw [← div_le_iff₀ hr]
    apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    apply (div_le_iff₀ hr).mpr
    apply le_of_tendsto hlim
    have htend : ∀ᶠ n : ℕ in atTop, r / tangentScale n ≤ t := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r / t)] with n hn
      apply (div_le_iff₀ (tangentScale_pos n)).mpr
      have := (div_le_iff₀ ht.1).mp hn
      unfold tangentScale
      nlinarith only [this, ht.1.le]
    filter_upwards [tangentFilter_le_atTop htend, tangentFilter_le_atTop (parameter_eventually r hr.le)]
      with n hn hi
    exact (mul_le_mul_of_nonneg_left (radial_ratio_mono hT a b ⟨div_pos hr (tangentScale_pos n), hi.2⟩ ht hn)
      hr.le).trans_eq (mul_comm _ _)
  · rw [mul_comm]
    apply ge_of_tendsto hlim
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n hn
    exact mul_le_mul_of_nonneg_left (radialSlope_le_ratio a b ⟨div_pos hr (tangentScale_pos n), hn.2⟩) hr.le

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralOppositeRays
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable {X : Type*} [MetricSpace X] {x y o : X}

/-- Equal-parameter points on the two halves of a segment have exactly the
sum of their distances from the midpoint. -/
theorem opposite_segment_distance (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a.path t) (b.path t) = 2 * t * dist o x := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hxy : dist x y = 2 * dist o x := by linarith only [hx]
  have hy : dist o y = dist o x := by linarith only [ho.2, hx]
  have hxa := a.speed 1 (by simp) t ht
  have hby := b.speed t ht 1 (by simp)
  have hao := a.speed t ht 0 (by simp)
  have hob := b.speed 0 (by simp) t ht
  rw [a.finish, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hxa
  rw [b.finish, hy, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hby
  rw [a.start, sub_zero, abs_of_nonneg ht.1] at hao
  rw [b.start, hy, zero_sub, abs_neg, abs_of_nonneg ht.1] at hob
  have hu := dist_triangle (a.path t) o (b.path t)
  have hl := (dist_triangle x (a.path t) y).trans
    (add_le_add (le_rfl (a := dist x (a.path t))) (dist_triangle (a.path t) (b.path t) y))
  rw [hxa, hby, hxy] at hl
  rw [hao, hob] at hu
  linarith only [hl, hu]

/-- Opposite directions at a midpoint attain the full separation speed. -/
theorem radialSlope_opposite (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) : radialSlope a b = 2 * dist o x := by
  have hratio (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      dist (a.path t) (b.path t) / t = 2 * dist o x := by
    rw [opposite_segment_distance ho a b ⟨ht.1.le, ht.2⟩]
    field_simp [ht.1.ne']
  apply le_antisymm
  · exact (radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩).trans_eq
      (hratio 1 ⟨zero_lt_one, le_rfl⟩)
  · apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    exact (hratio t ht).ge

/-- Opposite rays in the tangent space have linear separation at every
nonnegative parameter, including parameters beyond the original endpoints. -/
theorem tangentRay_opposite (hT : FractionTransport X) (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay b t) = 2 * t * dist o x := by
  rw [tangentRay_cross hT a b ht, radialSlope_opposite ho a b]
  ring

/-- If the two distances to the opposite rays obey the Euclidean quadratic
formula, the triangle inequality at arbitrarily large parameters bounds the
sum of the two squared distances at unit parameter. -/
theorem opposite_ray_quadratic_bound {A B α β : ℝ} (hA : 0 ≤ A) (a b : ℝ → ℝ)
    (htri : ∀ t, 0 ≤ t → 2 * t * A ≤ a t + b t)
    (ha : ∀ t, 0 ≤ t → a t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (α ^ 2 - A ^ 2 - B ^ 2))
    (hb : ∀ t, 0 ≤ t → b t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (β ^ 2 - A ^ 2 - B ^ 2)) :
    2 * (A ^ 2 + B ^ 2) ≤ α ^ 2 + β ^ 2 := by
  by_contra! h
  let gap := 2 * (A ^ 2 + B ^ 2) - (α ^ 2 + β ^ 2)
  have hgap : 0 < gap := sub_pos.mpr h
  let t := (2 * B ^ 2 + 1) / gap
  have ht : 0 ≤ t := div_nonneg (by positivity) hgap.le
  have hmul : t * gap = 2 * B ^ 2 + 1 := div_mul_cancel₀ _ hgap.ne'
  have hsq := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) ht) hA)
    ((mul_nonneg (mul_nonneg (by norm_num) ht) hA).trans (htri t ht))).mpr (htri t ht)
  dsimp only [gap] at hmul
  nlinarith only [hsq, sq_nonneg (a t - b t), ha t ht, hb t ht, hmul]

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TangentRatio
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {o x y : X}

theorem radialSlope_nonneg (a : RadialSegment o x) (b : RadialSegment o y) : 0 ≤ radialSlope a b := by
  refine le_csInf ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg dist_nonneg ht.1.le

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralMidpointTower
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u

attribute [local instance] stageFintype stageNontrivial

variable {J : Type}

private theorem representative_old [Inhabited J] {x : J ⊕ ℕ} {n : ℕ} (hx : birth x ≤ n) :
    representative (n + 1) x = some (representative n x) := by
  have hne : x ≠ Sum.inr n := by rintro rfl; simp [birth] at hx
  simp [representative, hne]
  rfl

private theorem representative_new [Inhabited J] (n : ℕ) :
    representative (J := J) (n + 1) (.inr n) = none := by
  simp [representative]
  rfl

private theorem scheduled_late [Encodable J] [Inhabited J] (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧ scheduled n = (x, y) := by
  let m := max (birth x) (birth y)
  let n := Nat.pair (Encodable.encode (x,y)) m
  exact ⟨n, (le_max_left _ _).trans (Nat.right_le_pair _ m),
    (le_max_right _ _).trans (Nat.right_le_pair _ m), by simp [scheduled, n]⟩

variable {k : Type u} [Field k] [Fintype J] [Inhabited J] [Encodable J]

private theorem extendAt_spec {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    (∀ T, (extendAt G a b).value (embedOld T) = G.value T) ∧
    (extendAt G a b).wireDistance (some a) none = G.wireDistance a b / 2 ∧
    (extendAt G a b).wireDistance none (some b) = G.wireDistance a b / 2 :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose_spec

private theorem stageDist_stable (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ)
    (hx : birth x ≤ n) (hy : birth y ≤ n) : stageDist F (n+1) x y = stageDist F n x y := by
  simp only [stageDist, representative_old hx, representative_old hy]
  exact (stagePoint F n).wireDistance_extension _ (extendAt_spec _ _ _).1 _ _

private theorem stage_midpoint (F : SpectralPoint k J) (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧
      stageDist F (n+1) x (.inr n) = stageDist F n x y / 2 ∧
      stageDist F (n+1) (.inr n) y = stageDist F n x y / 2 := by
  obtain ⟨n, hx, hy, hpair⟩ := scheduled_late x y
  refine ⟨n, hx, hy, ?_⟩
  simp only [stageDist, representative_old hx, representative_old hy, representative_new, stagePoint, hpair]
  exact (extendAt_spec _ _ _).2

end WireTensor

namespace WireTensor.SpectralPoint

universe u

attribute [local instance] stageFintype stageNontrivial

open VPVNP.SpectralGeometry VPVNP.WireGeometry

variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nontrivial J]

/-- The finite spectral pseudometric extends to a countable pseudometric
space with a midpoint for each pair. Each finite configuration of the new
space occurs, with scale one, in a finite spectral point. -/
theorem exists_midpoint_tower (F : SpectralPoint k J) :
    ∃ M : PseudoMetricSpace (J ⊕ ℕ),
      (∀ a b : J, @dist (J ⊕ ℕ) M.toDist (.inl a) (.inl b) = F.wireDistance a b) ∧
      @RealizableConfigurations k _ _ M ∧ ∀ a b, ∃ z, @AtFraction _ M a b (1 / 2) z := by
  classical
  let : Encodable J := Fintype.toEncodable J
  let : Inhabited J := Classical.inhabited_of_nonempty inferInstance
  let M := unionPseudoMetric birth (stageDist F) (stageDist_stable F)
    (fun n _ ↦ (stagePoint F n).wireDistance_self _)
    (fun n _ _ ↦ (stagePoint F n).wireDistance_comm _ _)
    (fun n _ _ _ ↦ (stagePoint F n).wireDistance_triangle _ _ _)
  refine ⟨M, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro m f
    obtain ⟨n, _, hn⟩ := unionDist_finite_stage (stageDist_stable F) f
    exact ⟨{ Parties := TowerStage J n, spectrum := stagePoint F n, scale := 1,
             scale_pos := zero_lt_one, label := fun i ↦ representative n (f i),
             distances := fun i j ↦ (hn i j).trans (one_mul _).symm }⟩
  · intro x y
    obtain ⟨n, hx, hy, hl, hr⟩ := stage_midpoint F x y
    refine ⟨.inr n, ?_⟩
    have hn : birth (J := J) (.inr n) ≤ n + 1 := le_rfl
    change unionDist birth (stageDist F) x (.inr n) = (1 / 2) * unionDist birth (stageDist F) x y ∧
      unionDist birth (stageDist F) (.inr n) y = (1 - 1 / 2) * unionDist birth (stageDist F) x y
    rw [unionDist_eq_stage (stageDist_stable F) hx hy,
      unionDist_eq_stage (stageDist_stable F) (Nat.le_succ_of_le hx) hn,
      unionDist_eq_stage (stageDist_stable F) hn (Nat.le_succ_of_le hy), hl, hr]
    constructor <;> ring

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedRelocation
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open WireGeometry
open scoped NNReal

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

private theorem divide_exterior_wire {x y z h p m u t : ℝ} (hh : 0 < h)
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (bound : x * h ^ t ≤ y * h ^ (u * t) * p ^ ((1 - u) * t) +
      z * m ^ (u * t) * h ^ ((1 - u) * t)) :
    x ≤ y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t) := by
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hh t)).mp
  calc
    x * h ^ t ≤ _ := bound
    _ = (y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t)) * h ^ t := by
      rw [show h ^ t = h ^ (u * t) * h ^ ((1 - u) * t) by rw [← Real.rpow_add hh]; congr 1; ring]
      rw [Real.div_rpow hp hh.le, Real.div_rpow hm hh.le]
      field_simp

private theorem geometric_bound_of_equal_values {x y z u : ℝ} (hx : 0 < x)
    (hy : x = y) (hz : x = z) : x ≤ y ^ (1 - u) * z ^ u := by
  rw [← hy, ← hz, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

/-- Lemma A.1. Placing a marked tensor index at a fractional point gives a
spectral value bounded by the weighted geometric mean of the endpoint
placements. The bound also holds for zero coefficient arrays. -/
theorem value_marked_atFraction_le (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a b c : J)
    (T : ((j : J) → B j) → I → k) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hfrac : @AtFraction J F.wirePseudoMetric a b u c) :
    (F.value (marked B I c T) : ℝ) ≤
      (F.value (marked B I a T) : ℝ) ^ (1 - u) * (F.value (marked B I b T) : ℝ) ^ u := by
  classical
  let v (j : J) : ℝ := F.value (marked B I j T)
  change v c ≤ v a ^ (1 - u) * v b ^ u
  have hnonneg (j : J) : 0 ≤ v j := (F.value _).coe_nonneg
  by_cases hz : F.value (marked B I c T) = 0
  · have hc : v c = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hz
    rw [hc]
    exact mul_nonneg (Real.rpow_nonneg (hnonneg a) _) (Real.rpow_nonneg (hnonneg b) _)
  have hpos (j : J) : 0 < v j := by
    apply lt_of_le_of_ne (hnonneg j)
    intro h
    exact hz ((F.value_marked_eq_zero_iff B I j c T).mp (NNReal.eq h.symm))
  have hI : Nonempty I := by
    rcases isEmpty_or_nonempty I with h | h
    · exact False.elim <| hz <| F.value_zero _ (funext fun x ↦ isEmptyElim ((x c).2 rfl))
    · exact h
  have hIpos := Fintype.card_pos (α := I)
  obtain ⟨hac, hcb⟩ := hfrac
  change F.wireDistance a c = u * F.wireDistance a b at hac
  change F.wireDistance c b = (1 - u) * F.wireDistance a b at hcb
  by_cases ht : F.wireDistance a b = 0
  · rw [ht, mul_zero] at hac hcb
    exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I a c T hac).symm)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I c b T hcb))
  by_cases hOne : Fintype.card I = 1
  · exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c a T hOne))
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c b T hOne))
  have ht' : 0 < F.wireDistance a b := lt_of_le_of_ne (F.wireDistance_nonneg _ _) (Ne.symm ht)
  have hq : 2 ≤ Fintype.card I := by omega
  obtain ⟨hs₀, hs₁⟩ := relocation_log_bounds hq (hpos b) (hpos a) ht'
    (F.value_marked_move_le B I a b T) (by
      rw [F.wireDistance_comm a b]
      exact F.value_marked_move_le B I b a T)
  apply relocation_of_power_bounds hq (hpos b) (hpos a) ht' hu₀ hu₁ hs₀ hs₁
  intro n _ h hh hQ
  let Bn (j : J) := Fin n → B j
  let Q := Fintype.card I ^ n
  let Tn (x : (j : J) → Bn j) (i : Fin Q) := markedPowerTable n T x ((markedPowerIndex I n).symm i)
  have hv (j : J) : (F.value (marked Bn (Fin Q) j Tn) : ℝ) = v j ^ n := by
    simpa only [Bn, Q, Tn, v, NNReal.coe_pow] using
      congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_markedPower_fin B I j T n)
  have bound := F.value_marked_exterior_bound Bn hh hQ c a b Tn
  rw [hv, hv, hv, hac, hcb] at bound
  obtain ⟨hposH, _, _⟩ := VPVNP.ExteriorLevelRates.choose_adjacent_pos hh hQ
  exact divide_exterior_wire (by exact_mod_cast hposH) (by positivity) (by positivity) bound

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TwoMarkedTransport
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical

universe u v
variable {k : Type u} {J : Type v} (B : J → Type) [∀ j, Fintype (B j)]
    (I K : Type) [Fintype I] [Fintype K]
    (T : ((j : J) → B j) → I → K → k)

variable [Fintype J] [Field k]

theorem twoMarked_first_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = b → K)) I a (holdSecond B I K T b)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (B j × (j = b → K)) × (j = a → I) ≃ B j × (j = a → I) × (j = b → K) :=
    { toFun x := (x.1.1, x.2, x.1.2)
      invFun x := ((x.1, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

theorem twoMarked_second_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = a → I)) K b (holdFirst B I K T a)
    Restricts P U ∧ Restricts U P := by
  exact restricts_of_reindex
    (fun j ↦ Equiv.prodAssoc (B j) (j = a → I) (j = b → K)) (fun _ ↦ rfl)

/-- With trivial background and the identity coefficient table, the two
marked legs give the equality wire at their chosen parties. -/
theorem twoMarked_wire_mutual (a b : J) :
    let W := twoMarked (fun _ : J ↦ Unit) I I (fun _ i j ↦ if i = j then (1 : k) else 0) a b
    Restricts W (wire a b I) ∧ Restricts (wire a b I) W := by
  let e (j : J) : (j = a → I) × (j = b → I) ≃ Unit × (j = a → I) × (j = b → I) :=
    { toFun x := ((), x)
      invFun x := x.2
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Combining first-index and second-index relocation bounds gives the four
independent endpoint weights of (A.4). -/
theorem twoMarked_independent_bound (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (first : (F.value (twoMarked B I K T c d) : ℝ) ≤
      (F.value (twoMarked B I K T (a false) d) : ℝ) ^ (1-u) *
      (F.value (twoMarked B I K T (a true) d) : ℝ) ^ u)
    (second : ∀ i, (F.value (twoMarked B I K T (a i) d) : ℝ) ≤
      (F.value (twoMarked B I K T (a i) (b false)) : ℝ) ^ (1-v) *
      (F.value (twoMarked B I K T (a i) (b true)) : ℝ) ^ v) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  have h₀ := Real.rpow_le_rpow (by positivity) (second false) (sub_nonneg.mpr hu.2)
  have h₁ := Real.rpow_le_rpow (by positivity) (second true) hu.1
  have h := first.trans (mul_le_mul h₀ h₁ (by positivity) (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h
  simp only [Fintype.prod_bool, SpectralGeometry.independentCoupling, Bool.false_eq_true,
    ↓reduceIte]
  simpa only [mul_comm, mul_assoc, mul_left_comm] using h

/-- Equation (A.4). Relocation of each mark bounds the value at the two
fractional points by the independent product of all four endpoint values. -/
theorem SpectralPoint.value_twoMarked_atFraction_le (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction _ F.wirePseudoMetric (a false) (a true) u c)
    (hd : @WireGeometry.AtFraction _ F.wirePseudoMetric (b false) (b true) v d) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  apply twoMarked_independent_bound B I K T F a b c d hu hv
  · simp only [F.value_eq_of_mutual (twoMarked_first_mutual B I K T _ d)]
    exact F.value_marked_atFraction_le _ I _ _ _ _ hu.1 hu.2 hc
  · intro i
    simp only [F.value_eq_of_mutual (twoMarked_second_mutual B I K T (a i) _)]
    exact F.value_marked_atFraction_le _ K _ _ _ _ hv.1 hv.2 hd

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TwoMarkedSplit
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v

attribute [instance] TwoMarkedNode.finiteBasis

namespace TwoMarkedNode

variable {k : Type u} {J : Type v} {I K : Type} [Fintype I] [Fintype K]

variable [Fintype J] [Field k]

theorem value_wire (F : SpectralPoint k J) (q : ℕ) (a b : J) :
    F.value ((wire q).place a b) = F.value (WireTensor.wire a b (Fin q)) :=
  F.value_eq_of_mutual (twoMarked_wire_mutual (k := k) (Fin q) a b)

/-- At each placement the sum of the two child arrays represents the parent
times the identity wire on the exterior level. -/
theorem value_exterior_split {q : ℕ} (F : SpectralPoint k J) (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ x y : J) (b : ℕ) :
    F.value (W.place x y) * F.value (WireTensor.wire a₀ a₁ (Level q b)) ≤
      F.value ((W.exteriorChild a₀ a₁ b true).place x y) +
      F.value ((W.exteriorChild a₀ a₁ b false).place x y) := by
  let P := (W.exteriorChild a₀ a₁ b true).place x y
  let M := (W.exteriorChild a₀ a₁ b false).place x y
  let Z := Tensor.mk P.Basis P.finiteBasis (fun z => P.coeff z + M.coeff z)
  let U := tensorProduct (W.place x y) (WireTensor.wire a₀ a₁ (Level q b))
  let e (j : J) : Z.Basis j ≃ U.Basis j :=
    { toFun z := ((z.1.1, z.2), z.1.2)
      invFun z := ((z.1.1, z.2), z.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  have h : Restricts U Z ∧ Restricts Z U := by
    apply restricts_of_reindex e
    intro z
    let α := (z a₀).1.2.1 rfl
    let β := (z a₁).1.2.2 rfl
    let i := (z x).2.1 rfl
    let t (j : Fin q) := W.coeff (fun p => (z p).1.1) j ((z y).2.2 rfl)
    change (∑ j, t j * exteriorOperator b true β α i j) +
      (∑ j, t j * exteriorOperator b false β α i j) =
      t i * (@ite k (α = β) (Classical.propDecidable _) 1 0)
    simp only [exteriorOperator, ↓reduceIte, Bool.false_eq_true]
    rw [matrix_car_apply]
    by_cases h : α = β <;> simp [h, eq_comm]
  rw [← F.value_tensorProduct, F.value_eq_of_mutual h]
  exact F.value_add_le (B := P.Basis) P.coeff M.coeff

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifBase
section

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBase

open WireTensor WireTensor.RestrictionClass

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]
variable {D S : Type} [Fintype D] [Fintype S] {W Z : Type*} [Fintype W] [Finite Z]

private theorem selector_expansion {A : Type*} [CommSemiring A] (y : W → A) (K h : ℕ) :
    (K : A) * (∑ i, y i) ^ h =
      ∑ σ : Fin K × (Fin h → W), ∏ j, y (σ.2 j) := by
  rw [Fintype.sum_pow, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem copy_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    (hs : StrictAtSpectrum k a b c d z w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ h : ℕ,
      binaryNetworkClass (k := k) a b z ^ h ≤
        (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h := by
  classical
  let a₀ := Classical.choice (inferInstance : Nonempty J)
  let rank := flatteningRankHom (k := k) a₀
  let : CharZero (RestrictionClass k J) := rank.charZero
  let X := binaryNetworkClass (k := k) a b z
  let Y : RestrictionClass k J := ∑ i, binaryNetworkClass c d (w i)
  have comp (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) : f X < f Y := by
    let F := toSpectralPoint f hf
    obtain ⟨i, hi⟩ := hs F
    have h₁ : f X < f (binaryNetworkClass c d (w i)) := by
      change (F.value (binaryWires a b z) : ℝ) < (F.value (binaryWires c d (w i)) : ℝ)
      rw [F.value_binary_wireNetwork, F.value_binary_wireNetwork]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hi
    change _ < f (∑ j, binaryNetworkClass c d (w j))
    rw [map_sum]
    exact h₁.trans_le (Finset.single_le_sum
      (fun j _ ↦ by simpa using hf (orderBounds.zero_le (binaryNetworkClass c d (w j))))
      (Finset.mem_univ i))
  have hy : Y ≠ 0 := by
    intro hY
    let F := flatteningPoint (k := k) a₀
    have hm := ofSpectralPoint_monotone F
    have hx := comp (ofSpectralPoint F) hm
    rw [hY, map_zero] at hx
    exact hx.not_ge (by simpa using hm (orderBounds.zero_le X))
  exact Spectral.strict_spectral_comparison orderBounds rank (flatteningRankHom_monotone a₀) hy comp

private theorem baseIdentity_of_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    {K h : ℕ} (bound : binaryNetworkClass (k := k) a b z ^ h ≤
      (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h) :
    BaseIdentity k a b c d z w K h := by
  classical
  apply ordinary_sum_of_class_le
  change binaryNetworkClass (k := k) a b (fun e ↦ h * z e) ≤
    ∑ σ : Fin K × (Fin h → W), binaryNetworkClass c d (payload w σ.2)
  rw [binaryNetworkClass_pow]
  rw [selector_expansion] at bound
  have term (σ : Fin K × (Fin h → W)) :
      binaryNetworkClass (k := k) c d (payload w σ.2) =
        ∏ j, binaryNetworkClass c d (w (σ.2 j)) :=
    binaryNetworkClass_sum c d Finset.univ (fun j ↦ w (σ.2 j))
  simp_rw [term]
  exact bound

private theorem cast_mono {n m : ℕ} (h : n ≤ m) :
    (n : RestrictionClass k J) ≤ (m : RestrictionClass k J) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [Nat.cast_add, add_zero] using
    orderBounds.add_mono (le_refl (n : RestrictionClass k J)) (orderBounds.zero_le (r : _))

/-- A single copy count gives base identities for every demand profile in a
finite grid and every power, over the specified field. -/
theorem uniform_base_identity (a b : D → J) (c d : S → J) (z : Z → D → ℕ) (w : W → S → ℕ)
    (hs : ∀ j, StrictAtSpectrum k a b c d (z j) w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ j h, BaseIdentity k a b c d (z j) w K h := by
  classical
  let := Fintype.ofFinite Z
  choose K _ hbound using fun j ↦ copy_bound a b c d (z j) w (hs j)
  let N := (∑ j, K j) + 1
  refine ⟨N, Nat.le_add_left _ _, fun j h ↦ baseIdentity_of_bound _ _ _ _ _ _ ?_⟩
  have hj : K j ≤ N := (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (K i))
    (Finset.mem_univ j)).trans (Nat.le_succ _)
  apply (hbound j h).trans
  simpa only [mul_comm] using
    orderBounds.mul_mono ((∑ i, binaryNetworkClass (k := k) c d (w i)) ^ h) (cast_mono hj)

open MotifGrid

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

end MotifBase

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedEndpointOperation
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open scoped Classical

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

namespace TwoMarkedNode

variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]
  (W : TwoMarkedNode k J I K) (op : H → H → I → I → k)

/-- Apply the matrix to the old marked leg at the row endpoint, using a wire to
supply the column index. Coincident endpoints are allowed. -/
theorem child_same_right_restriction (s p y : J) :
    Restricts (tensorProduct (W.place p y) (WireTensor.wire s p H))
      ((W.child s p op).place p y) := by
  let P := W.place p y
  let U := tensorProduct P (WireTensor.wire s p H)
  let V := (W.child s p op).place p y
  let L (j : J) (o : V.Basis j) (z : U.Basis j) : k :=
    (if o.1.1 = z.1.1 ∧ o.2.2 = z.1.2.2 ∧ o.1.2.1 = z.2.1 then 1 else 0) *
      (if h : j = p then op (o.1.2.2 h) (z.2.2 h) (o.2.1 h) (z.1.2.1 h) else 1)
  refine ⟨L, ?_⟩
  funext o
  let e : (((∀ j, W.Basis j) × I × K) × (H × H)) ≃ ((j : J) → U.Basis j) :=
    ((markedPairEquiv W.Basis I K p y).prodCongr (wirePairEquiv H s p)).trans
      (Equiv.arrowProdEquivProdArrow J P.Basis (WireTensor.wire (k := k) s p H).Basis).symm
  let f (z : (j : J) → U.Basis j) := (∏ j, L j (o j) (z j)) * U.coeff z
  let bg (j : J) := (o j).1.1
  let idx := (o p).2.1 rfl
  let second := (o y).2.2 rfl
  let col := (o s).1.2.1 rfl
  let row := (o p).1.2.2 rfl
  have eval (b : ∀ j, W.Basis j) (old : I) (v : K) (r t : H) :
      f (e ((b,old,v),(r,t))) =
        (if bg = b ∧ second = v ∧ col = r then 1 else 0) *
          op row t idx old * (W.coeff b old v * (if r = t then 1 else 0)) := by
    change (∏ j, (if (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)
      then (1 : k) else 0) *
        (if h : j = p then op ((o j).1.2.2 h) t ((o j).2.1 h) old else 1)) *
      (W.coeff b old v * (if r = t then 1 else 0)) = _
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    have hp : (∀ j, (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)) ↔
        bg = b ∧ second = v ∧ col = r := by
      constructor
      · intro h
        exact ⟨funext (fun j ↦ (h j).1), congrFun (h y).2.1 rfl, congrFun (h s).2.2 rfl⟩
      · rintro ⟨rfl,rfl,rfl⟩ j
        refine ⟨rfl, ?_, ?_⟩
        all_goals funext h; subst j; rfl
    simp only [hp]
    rw [Fintype.prod_dite_eq']
  change (∑ z, f z) = V.coeff o
  rw [← e.sum_comp f]
  simp_rw [Fintype.sum_prod_type, eval]
  simp [ite_mul, mul_ite, ite_and, V, place, twoMarked, child, bg, col, row, idx, second,
    mul_comm]

/-- At the column endpoint, swap the two exterior legs before applying the matrix. -/
theorem child_same_left_restriction (s p y : J) :
    Restricts (tensorProduct (W.place s y) (WireTensor.wire s p H))
      ((W.child s p op).place s y) := by
  have h := W.child_same_right_restriction (fun α β ↦ op β α) p s y
  refine ((Restricts.refl _).tensorProduct (wire_swap s p H).1).trans (h.trans ?_)
  let P := (W.child p s (fun α β ↦ op β α)).place s y
  let V := (W.child s p op).place s y
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      invFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (restricts_of_reindex (T := P) (U := V) e (fun _ ↦ rfl)).1

/-- Both operators can act at either endpoint. The single exterior wire costs
its dimension raised to the distance between the two fixed endpoints. -/
theorem value_child_same_le (F : SpectralPoint k J) (s p x y : J) (hx : x = s ∨ x = p)
    (hH : 0 < Fintype.card H) :
    (F.value ((W.child s p op).place x y) : ℝ) ≤
      (F.value (W.place x y) : ℝ) * (Fintype.card H : ℝ) ^ F.wireDistance s p := by
  have h : Restricts (tensorProduct (W.place x y) (WireTensor.wire s p H))
      ((W.child s p op).place x y) := by
    rcases hx with rfl | rfl
    · exact W.child_same_left_restriction op _ _ _
    · exact W.child_same_right_restriction op _ _ _
  have hb := NNReal.coe_le_coe.mpr (F.monotone h)
  rwa [F.value_tensorProduct, NNReal.coe_mul, F.value_wire_equiv _ _ (Fintype.equivFin H),
    F.value_wire_eq_rpow _ _ hH] at hb

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TwoMarkedSplitBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.TwoMarkedNode

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J]
variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]

/-- Regroup the second marked index with the background so that the child
has precisely the three movable roles used in the one-mark exterior split. -/
theorem child_splitMarkedTerm_mutual (W : TwoMarkedNode k J I K) (s p x y : J)
    (op : H → H → I → I → k) :
    let P := (W.child s p op).place x y
    let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
      (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
    Restricts P V ∧ Restricts V P := by
  let P := (W.child s p op).place x y
  let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
    (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.2 (some false), z.2 (some true)), z.2 none, z.1.2)
      invFun z := ((z.1.1, z.2.2), fun r => match r with
        | none => z.2.1
        | some false => z.1.2.1
        | some true => z.1.2.2)
      right_inv _ := rfl
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl }
  exact restricts_of_reindex e (fun _ => rfl)

/-- The ordinary endpoint bound uses the exterior level itself as the
identity wire for either child. -/
theorem value_exteriorChild_same_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (s i j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b s).place (A i) (B j)) : ℝ) ≤
      (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A i) (B j)) : ℝ) := by
  have hi : A i = A false ∨ A i = A true := by cases i <;> simp
  have hH : 0 < Fintype.card (Level q b) := by
    rw [card_level]
    exact Nat.choose_pos hbq.le
  simpa only [exteriorChild, card_level, mul_comm] using
    W.value_child_same_le (exteriorOperator b s) F (A false) (A true) (A i) (B j) hi hH

private theorem level_nonempty {q b : ℕ} (h : b ≤ q) : Nonempty (Level q b) :=
  Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos h)

/-- At the column endpoint the positive branch is supplied from the row
endpoint through the level one degree higher. -/
theorem value_exteriorChild_plus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b true).place (A false) (B j)) : ℝ) ≤
      (q.choose (b+1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A true) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b+1)) := level_nonempty hbq
  let op := exteriorOperator (k := k) (q := q) b true
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A false) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A true) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A false) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A true) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_plus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b+1)) (A false) (A false) (A true) (A true)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun i α z => entry k (Fock.create k i) z α)
    (fun l β z => entry k (Fock.contract k l) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

/-- At the row endpoint the negative branch is supplied from the column
endpoint through the level one degree lower. -/
theorem value_exteriorChild_minus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b false).place (A true) (B j)) : ℝ) ≤
      (q.choose (b-1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A false) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b-1)) := level_nonempty (by omega)
  let op := exteriorOperator (k := k) (q := q) b false
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A true) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A false) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A true) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A false) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_minus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b-1)) (A true) (A false) (A true) (A false)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun l α z => entry k (Fock.contract k l) z α)
    (fun i β z => entry k (Fock.create k i) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

end WireTensor.TwoMarkedNode

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireCoupling
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open SpectralGeometry

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)

theorem wireEndpointTable_gap (A B : Bool → J) (j : Bool) :
    |columnGap (F.wireEndpointTable A B) j| ≤ F.wireDistance (A false) (A true) := by
  apply abs_le.mpr
  change -F.wireDistance (A false) (A true) ≤
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ∧
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ≤
      F.wireDistance (A false) (A true)
  have h₀ := F.wireDistance_triangle (A true) (A false) (B j)
  rw [F.wireDistance_comm (A true) (A false)] at h₀
  have h₁ := F.wireDistance_triangle (A false) (A true) (B j)
  constructor <;> linarith

private theorem endpoint_cost_eq_of_zero {u v : ℝ} (A B : Bool → J)
    (ht : F.wireDistance (A false) (A true) = 0) (ρ π : EndpointCoupling u v) :
    ρ.cost (F.wireEndpointTable A B) = π.cost (F.wireEndpointTable A B) := by
  have hgap (j) : columnGap (F.wireEndpointTable A B) j = 0 :=
    abs_nonpos_iff.mp (ht ▸ F.wireEndpointTable_gap A B j)
  apply sub_eq_zero.mp
  simp only [coupling_cost_sub, hgap, sub_self, mul_zero]

private theorem ancestry_pos {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {M : EndpointTable} (hgap : ∀ j, |columnGap M j| ≤ t) (p : List Bool) :
    0 < ancestry q t M p := by
  induction p using List.reverseRecOn with
  | nil => simp [ancestry]
  | append_singleton p b ih =>
    have hlev := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    have hn := Nat.choose_pos hlev.2.1.le
    simpa only [ancestry, List.reverseRecOn_concat] using mul_pos ih
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) t)

private theorem level_wire_value (A : Bool → J) {q b : ℕ} (hb : b ≤ q) :
    (F.value (WireTensor.wire (A false) (A true) (ExteriorLevels.Level q b)) : ℝ) =
    (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) := by
  rw [F.value_wire_equiv _ _ (Fintype.equivFin _), ExteriorLevels.card_level]
  exact F.value_wire_eq_rpow _ _ (Nat.choose_pos hb)

private theorem normalized_same {x y D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x ≤ H*y) : x / (D*H) ≤ y/D := by
  apply (div_le_div_iff₀ (mul_pos hD hH) hD).2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem normalized_cross {x y D H C t : ℝ} (hD : 0 < D) (hH : 0 < H) (hC : 0 ≤ C)
    (h : x ≤ C ^ t * y) : x / (D * H ^ t) ≤ (C/H) ^ t * (y/D) := by
  have ht := Real.rpow_pos_of_pos hH t
  rw [Real.div_rpow hC hH.le, div_mul_div_comm, mul_comm (H ^ t) D]
  exact div_le_div_of_nonneg_right h (mul_pos hD ht).le

private theorem normalized_split {x y z D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x*H ≤ y+z) : x/D ≤ y/(D*H) + z/(D*H) := by
  rw [← add_div, div_le_div_iff₀ hD (mul_pos hD hH)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem coupling_wire_power_bound {q : ℕ} (hq : 2 ≤ q)
    (A B : Bool → J) (c x : J) {u v : ℝ} (ρ π : EndpointCoupling u v)
    (ht : 0 < F.wireDistance (A false) (A true))
    (independent : ∀ W : TwoMarkedNode k J (Fin q) (Fin q), (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j)
    (a : ℕ) :
    (q : ℝ) ^ F.wireDistance c x ≤ (2 : ℝ) ^ a *
      (q : ℝ) ^ (π.cost (F.wireEndpointTable A B) + 2 * F.wireDistance (A false) (A true) * (1/2)^a) := by
  let t := F.wireDistance (A false) (A true)
  let M := F.wireEndpointTable A B
  let W (p : List Bool) := couplingNode (k := k) q t A M p
  let D (p : List Bool) := ancestry q t M p
  let b (p : List Bool) := couplingLevel q t (leafTable M p)
  let H (p : List Bool) := (q.choose (b p) : ℝ) ^ t
  let V (p : List Bool) (i j : J) := (F.value ((W p).place i j) : ℝ) / D p
  have hgap : ∀ j, |columnGap M j| ≤ t := F.wireEndpointTable_gap A B
  have hD (p) : 0 < D p := ancestry_pos hq ht hgap p
  have hb (p) : 1 ≤ b p ∧ b p < q := by
    obtain ⟨h₁, h₂, _⟩ := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    exact ⟨h₁, h₂⟩
  have hdim (p) : 0 < (q.choose (b p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hb p).2.le)
  have hH (p) : 0 < H p := Real.rpow_pos_of_pos (hdim p) t
  have hV (p : List Bool) (s : Bool) (i j : J) : V (p ++ [s]) i j =
      (F.value (((W p).exteriorChild (A false) (A true) (b p) s).place i j) : ℝ) / (D p * H p) := by
    simp only [V, W, D, H, b, couplingNode, ancestry, List.reverseRecOn_concat]
  have hroot (i j : J) : V [] i j = (q : ℝ) ^ F.wireDistance i j := by
    simp only [V, W, D, couplingNode, ancestry, List.reverseRecOn_nil, div_one, TwoMarkedNode.value_wire]
    exact F.value_wire_eq_rpow _ _ (by omega)
  have hend := endpoint_tree_bounds hq ht a M hgap (fun p i j => V p (A i) (B j))
    (fun p i j => div_nonneg (NNReal.coe_nonneg _) (hD p).le) (fun i j => (hroot (A i) (B j)).le)
    (fun p _ s i j => by
      rw [hV]
      exact normalized_same (hD p) (hH p) ((W p).value_exteriorChild_same_le F A B (b p) (hb p).2 s i j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_plus_le F A B (b p) (hb p).2 j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_minus_le F A B (b p) (hb p).2 j))
  rw [← hroot c x]
  apply coupling_tree_bound ρ π M hgap (by exact_mod_cast (show 1 ≤ q by omega)) a (fun p => V p c x)
  · intro p _
    rw [hV, hV]
    apply normalized_split (hD p) (hH p)
    have h := TwoMarkedNode.value_exterior_split F (W p) (A false) (A true) c x (b p)
    have h' := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_mul, NNReal.coe_add, F.level_wire_value A (hb p).2.le] at h'
    exact h'
  · intro p hp
    exact normalized_endpoint_product_bound ρ (by exact_mod_cast (show 0 < q by omega)) (hD p)
      (fun _ _ => NNReal.coe_nonneg _) (independent (W p)) (hend p hp.le)

/-- The two-mark independent product inequality implies the bound for every endpoint coupling. -/
theorem wireDistance_endpointCoupling_of_product_bound (A B : Bool → J) (c x : J)
    {u v : ℝ} (ρ π : EndpointCoupling u v)
    (independent : ∀ q : ℕ, 2 ≤ q → ∀ W : TwoMarkedNode k J (Fin q) (Fin q),
      (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  rcases (F.wireDistance_nonneg (A false) (A true)).eq_or_lt with hzero | ht
  · have val (i j : J) : (F.value ((TwoMarkedNode.wire 2).place i j) : ℝ) = (2 : ℝ) ^ F.wireDistance i j := by
      rw [TwoMarkedNode.value_wire]
      exact F.value_wire_eq_rpow _ _ (by decide : 0 < 2)
    have h := normalized_endpoint_product_bound (N := F.wireEndpointTable A B) (D := 1)
      ρ (by norm_num : (0 : ℝ) < 2) (by norm_num) (fun _ _ => NNReal.coe_nonneg _)
      (independent 2 (by decide) (TwoMarkedNode.wire 2))
      (fun i j => by simp only [div_one, val, wireEndpointTable]; rfl)
    rw [div_one, val, F.endpoint_cost_eq_of_zero A B hzero.symm ρ π] at h
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  · apply le_of_dyadic_amplification
    intro a n hn
    have hq : 2 ≤ (2:ℕ)^n := (le_refl 2).trans
      (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      F.coupling_wire_power_bound hq A B c x ρ π ht (independent _ hq) a

/-- Equation (A.3). Every coupling of the endpoint choices bounds the
distance between the two fractional points. -/
theorem wireDistance_endpointCoupling (A B : Bool → J) (c x : J) {u v : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction J F.wirePseudoMetric (A false) (A true) u c)
    (hx : @WireGeometry.AtFraction J F.wirePseudoMetric (B false) (B true) v x)
    (π : EndpointCoupling u v) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  apply F.wireDistance_endpointCoupling_of_product_bound A B c x (independentCoupling hu hv) π
  intro q _ W
  exact F.value_twoMarked_atFraction_le W.Basis (Fin q) (Fin q) W.coeff A B c x hu hv hc hx

/-- Lemma 2.2. Interpolating at the same fraction on two wire intervals
bounds the distance by the correspondingly weighted endpoint distances. -/
theorem fractionTransport :
    @WireGeometry.FractionTransport J F.wirePseudoMetric := by
  intro a b c d x y t ht₀ ht₁ hx hy
  let A (i : Bool) := if i then b else a
  let B (i : Bool) := if i then d else c
  have ht := And.intro ht₀ ht₁
  have e := F.wireDistance_endpointCoupling A B x y ht ht hx hy (diagonalCoupling ht)
  change F.wireDistance x y ≤ (1-t) * F.wireDistance a c + t * F.wireDistance b d
  simpa only [EndpointCoupling.cost, wireEndpointTable, A, B, diagonalCoupling,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero] using e

end WireTensor.SpectralPoint

namespace WireGeometry

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralSectorDistance
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

private theorem sectorDomain_interior {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    ((1/4, 1/4) : ℝ × ℝ) ∈ interior (sectorDomain S) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
       (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hsub : U ⊆ sectorDomain S := by
    intro p hp
    have hr₀ : 0 ≤ p.1 + p.2 := add_nonneg hp.1.le hp.2.1.le
    have hr₁ : p.1 + p.2 ≤ 1 := hp.2.2.le
    refine ⟨hp.1.le, hp.2.1.le, ?_⟩
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hS h0 h1 (sub_nonneg.mpr hr₁) hr₀ (show 1-(p.1+p.2)+(p.1+p.2)=1 by ring)
  apply interior_maximal hsub hopen
  change 0 < (1/4 : ℝ) ∧ 0 < (1/4 : ℝ) ∧ (1/4 : ℝ) + 1/4 < 1
  norm_num

private theorem dist_congr_zero {X : Type*} [PseudoMetricSpace X] {x y x' y' : X}
    (hx : dist x x' = 0) (hy : dist y y' = 0) : dist x y = dist x' y' := by
  rw [dist_comm x y, PseudoMetricSpace.dist_eq_of_dist_zero y hx, dist_comm y x',
    PseudoMetricSpace.dist_eq_of_dist_zero x' hy]

/-- The sector of two rays or segments with a linear equal-parameter distance
has exactly the Euclidean squared distances determined by its three side lengths. -/
theorem sectorPoint_dist_sq {X : Type*} [PseudoMetricSpace X]
    (k : Type*) [Field k] (hf : HasFractions X) (hT : FractionTransport X)
    (hX : RealizableConfigurations k X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r-s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r-s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S) :
    dist (sectorPoint hf a b p) (sectorPoint hf a b q)^2 =
      (p.1-q.1)^2*A^2 + (p.2-q.2)^2*B^2 + (p.1-q.1)*(p.2-q.2)*(A^2+B^2-c^2) := by
  let H := sectorPoint hf a b
  let D := sectorDomain S
  have hbase := sectorDomain_interior hS h0 h1
  obtain ⟨P, hP⟩ := exists_sector_seminorm (H := H) (sectorDomain_convex hS) hT
    (fun {x y} hx hy {t} ht ht' => sectorPoint_atFraction hf hT hS ha hb hc hx hy ht ht') hbase
  have hr (f : Fin 8 → ℝ × ℝ) (hf' : ∀ i, f i ∈ interior D) :
      WireTensor.RealizableUpToScale k (fun i j => P (f i - f j)) := by
    have hdist (i j : Fin 8) : dist (H (f i)) (H (f j)) = P (f i - f j) :=
      (dist_comm _ _).trans (hP _ (interior_subset (hf' j)) _ (interior_subset (hf' i)))
    simpa only [hdist] using hX 8 (fun i => H (f i))
  obtain ⟨L, W, C, hquad⟩ :=
    SpectralGeometry.sectorSeminorm_quadratic P isOpen_interior ⟨_, hbase⟩ hr
  have hdist (s t : ℝ × ℝ) (hs : s ∈ D) (ht : t ∈ D) :
      dist (H s) (H t)^2 = (s.1-t.1)^2*L + (s.2-t.2)^2*W + (s.1-t.1)*(s.2-t.2)*C := by
    rw [dist_comm, hP t ht s hs, hquad]
    rfl
  have ho : (0, 0) ∈ D := ⟨le_rfl, le_rfl, by simpa using h0⟩
  have he : (1, 0) ∈ D := ⟨zero_le_one, le_rfl, by simpa using h1⟩
  have hg : (0, 1) ∈ D := ⟨le_rfl, zero_le_one, by simpa using h1⟩
  obtain ⟨ho₁, ho₂⟩ := sectorPoint_boundary_distances hf a b hc ho
  obtain ⟨he₁, _⟩ := sectorPoint_boundary_distances hf a b hc he
  obtain ⟨_, hg₂⟩ := sectorPoint_boundary_distances hf a b hc hg
  have o₁ : dist (H (0,0)) (a 0) = 0 := by simpa [H, dist_comm] using ho₁
  have o₂ : dist (H (0,0)) (b 0) = 0 := by simpa [H] using ho₂
  have e₁ : dist (H (1,0)) (a 1) = 0 := by simpa [H, dist_comm] using he₁
  have g₂ : dist (H (0,1)) (b 1) = 0 := by simpa [H] using hg₂
  have hL := hdist _ _ ho he
  rw [dist_congr_zero o₁ e₁, ha 0 h0 1 h1] at hL
  norm_num at hL
  have hW := hdist _ _ ho hg
  rw [dist_congr_zero o₂ g₂, hb 0 h0 1 h1] at hW
  norm_num at hW
  have hC := hdist _ _ he hg
  rw [dist_congr_zero e₁ g₂, hc 1 h1] at hC
  norm_num at hC
  have heq : C = A^2+B^2-c^2 := by linarith only [hC, hL, hW]
  rw [← hL, ← hW, heq] at hdist
  exact hdist p q hp hq

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralCurvature
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable (k : Type*) [Field k] {X : Type*} [MetricSpace X] {o x y z : X}

private theorem tangentRay_vertex_sq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (a : RadialSegment o x) (c : RadialSegment o z) (t : ℝ) (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay c 1) ^ 2 =
      t ^ 2 * dist o x ^ 2 + dist o z ^ 2 +
        t * (radialSlope a c ^ 2 - dist o x ^ 2 - dist o z ^ 2) := by
  let f := tangent_hasFractions hf o
  let A := tangentRay a
  let C := tangentRay c
  have hc (r : ℝ) (hr : r ∈ Ici 0) : dist (A r) (C r) = radialSlope a c * r :=
    tangentRay_cross hT a c hr
  have haxis₁ := sectorPoint_axis_left f A C hc ht (show t ∈ Ici 0 from ht)
  have haxis₂ := sectorPoint_axis_right f A C hc (r := 1) zero_le_one (by norm_num : (1 : ℝ) ∈ Ici 0)
  let p : ℝ × ℝ := (t, 0)
  let q : ℝ × ℝ := (0, 1)
  have hp : p ∈ sectorDomain (Ici 0) := ⟨ht, le_rfl, by simpa [p] using ht⟩
  have hq : q ∈ sectorDomain (Ici 0) := ⟨le_rfl, zero_le_one, by norm_num [q]⟩
  have hsq := sectorPoint_dist_sq k f hTT (tangent_realizableConfigurations hr o)
    (convex_Ici _) (by norm_num : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0)
    (fun _ hr _ hs ↦ tangentRay_speed a hr hs) (fun _ hr _ hs ↦ tangentRay_speed c hr hs)
    hc hp hq
  have heq : dist (A t) (C 1) = dist (sectorPoint f A C p) (sectorPoint f A C q) := calc
    dist (A t) (C 1) = dist (C 1) (A t) := dist_comm _ _
    _ = dist (C 1) (sectorPoint f A C p) := PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₁
    _ = dist (sectorPoint f A C p) (C 1) := dist_comm _ _
    _ = _ := (PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₂).symm
  change dist (A t) (C 1) ^ 2 = _
  rw [heq, hsq]
  dsimp only [p,q]
  ring

private theorem opposite_slopes (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) :
    2 * (dist o x ^ 2 + dist o z ^ 2) ≤ radialSlope a c ^ 2 + radialSlope b c ^ 2 := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hy : dist o y = dist o x := by linarith only [hx, ho.2]
  apply opposite_ray_quadratic_bound dist_nonneg
    (fun t ↦ dist (tangentRay a t) (tangentRay c 1)) (fun t ↦ dist (tangentRay b t) (tangentRay c 1))
  · intro t ht
    rw [← tangentRay_opposite hT ho a b ht, dist_comm (tangentRay b t) (tangentRay c 1)]
    exact dist_triangle _ _ _
  · exact tangentRay_vertex_sq k hf hT hTT hr a c
  · intro t ht
    simpa only [hy] using tangentRay_vertex_sq k hf hT hTT hr b c t ht

/-- Lemma 4.1's inequality when the segment transport inequalities (2.2)
are given in the space and its rescaling at the marked midpoint. -/
theorem squared_midpoint_of_transport (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (z : X) :
    2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  obtain ⟨a⟩ := exists_radialSegment hf hT o x
  obtain ⟨b⟩ := exists_radialSegment hf hT o y
  obtain ⟨c⟩ := exists_radialSegment hf hT o z
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o]
  rw [hx] at h
  linarith only [h, h₁, h₂]

/-- Equation (4.2) from spectral configurations, using the six-point wire
transport law of Lemma 2.2. No completeness assumption on the target is needed. -/
theorem hasCATZeroSegments_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X) :
    SpectralGeometry.HasCATZeroSegments X := by
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hr
  apply hasCATZeroSegments_of_midpoint hf hT
  intro x y z o ho
  exact squared_midpoint_of_transport k hf hT
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho z

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GeodesicExtension
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

/-- Fractional points in a space with spectral transport form a unique
constant-speed geodesic between any two endpoints. -/
theorem existsUnique_segment {X : Type*} [MetricSpace X] (hf : HasFractions X)
    (ht : FractionTransport X) (a b : X) :
    ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  apply SpectralGeometry.existsUnique_constantSpeedSegment _ a b
  intro x y t
  obtain ⟨z, hz⟩ := hf x y t t.property.1 t.property.2
  exact ⟨z, hz, fun _ hw ↦ atFraction_unique ht t.property.1 t.property.2 hw hz⟩

/-- The completion step of Corollary 2.5, using six-point spectral transport
for Lemma 2.2. The isometric map sends exactly the pairs at wire distance
zero to the same point. -/
theorem exists_geodesic_completion_of_wire_transport {k : Type*} [Field k]
    {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)
    (hwire : ∀ (K : Type) [Fintype K] [Nontrivial K] (G : SpectralPoint k K),
      @FractionTransport K G.wirePseudoMetric) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasFractions X ∧ FractionTransport X ∧
      ∀ a b : X, ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
        ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  obtain ⟨M, hJ, hR, hm⟩ := F.exists_midpoint_tower
  let : PseudoMetricSpace (J ⊕ ℕ) := M
  let X := UniformSpace.Completion (J ⊕ ℕ)
  have hX : RealizableConfigurations k X := fun n p ↦ RealizableUpToScale.completion (hR n) p
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hX
  have hmid := midpoints_of_dense_isometry ((↑) : J ⊕ ℕ → X)
    UniformSpace.Completion.coe_isometry UniformSpace.Completion.denseRange_coe hm
    (fractionTransport_of_realizable hwire hR)
  have hf : HasFractions X := by
    intro x y t ht ht'
    apply SpectralGeometry.exists_fractionalPoint_of_midpoints _ x y ht ht'
    intro a b
    obtain ⟨z, hl, hr⟩ := hmid a b
    exact ⟨z, by linarith only [hl], by linarith only [hr]⟩
  exact ⟨X, inferInstance, inferInstance, fun a ↦ ((Sum.inl a : J ⊕ ℕ) : X),
    fun a b ↦ (UniformSpace.Completion.dist_eq _ _).trans (hJ a b),
    hX, hf, hT, existsUnique_segment hf hT⟩

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireCATZero
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor SpectralGeometry

/-- Every geodesic space with finite configurations realized by wire metrics
satisfies the CAT(0) squared-distance comparison (4.2). -/
theorem hasCATZeroSegments_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) : HasCATZeroSegments X :=
  hasCATZeroSegments_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr

end WireGeometry

namespace WireTensor.SpectralPoint

open WireGeometry SpectralGeometry

variable {k : Type*} [Field k] {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)

/-- A complete CAT(0) space realizes all the distances of the given wire
pseudometric. Its own finite distance arrays remain spectrally realizable. -/
theorem exists_catZero_completion :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasCATZeroSegments X := by
  obtain ⟨X, _, _, e, he, hr, hf, _, _⟩ :=
    exists_geodesic_completion_of_wire_transport F (fun _ _ _ G ↦ G.fractionTransport)
  exact ⟨X, inferInstance, inferInstance, e, he, hr, hasCATZeroSegments_of_realizable k hf hr⟩

/-- Distance-preserving CAT(0) realization used in the cube obstruction. -/
theorem catZero_embedding :
    ∃ (X : Type) (_ : MetricSpace X) (_ : HasCATZeroSegments X) (e : J → X),
      ∀ a b, dist (e a) (e b) = F.wireDistance a b := by
  obtain ⟨X, _, _, e, he, _, hc⟩ := F.exists_catZero_completion
  exact ⟨X, inferInstance, hc, e, he⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeIdentity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP VPVNP.MotifBase VPVNP.WireTensor

private theorem colors_constant {a : ℕ} (c : Vertex a → Fin 2)
    (hedge : ∀ e : Edge a, c e.1 = c (head e)) (i j : Vertex a) : c i = c j := by
  have invariant (w : Vertex a) : ∀ x, c x = c (x+w) := by
    refine Pi.single_induction (fun w : Vertex a ↦ ∀ x, c x = c (x+w)) w ?_ ?_ ?_
    · simp
    · intro w z hw hz x
      exact (hw x).trans (by simpa only [add_assoc] using hz (x+w))
    · intro i v
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) v with rfl | rfl
      · simp
      · intro x; exact hedge (x,i)
  simpa only [add_sub_cancel] using invariant (j-i) i

private theorem strict_on_edge (k : Type*) [Field k] (n b s : ℕ)
    (hs : b * ((2 : ℝ)^n * Real.sqrt (n+1)) < s) :
    StrictAtSpectrum k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) := by
  classical
  intro F
  let d (e : Edge (n+1)) := F.wireDistance e.1 (head e)
  obtain ⟨e, _, he⟩ := Finset.exists_max_image (Finset.univ : Finset (Edge (n+1))) d
    Finset.univ_nonempty
  have hm : 0 < d e := by
    obtain ⟨j, hj⟩ := F.exists_pos_connected_wireDistance Prod.fst head colors_constant
    exact hj.trans_le (he j (Finset.mem_univ _))
  obtain ⟨X, _, hc, f, hdist⟩ := F.catZero_embedding
  have hb := antipodal_distance_le n hc f hm.le (fun x i ↦ by
    rw [hdist]; exact he (x,i) (Finset.mem_univ _))
  simp_rw [hdist] at hb
  refine ⟨e, ?_⟩
  rw [← Finset.mul_sum]
  calc
    _ ≤ (b : ℝ) * (2^n * Real.sqrt (n+1) * d e) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ < (s : ℝ) * d e := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hs hm
    _ = _ := by simp [onEdge, d]

/-- Arbitrarily large block widths admit the cube identity. The term index consists of
one of `K` copies and `h` edges, whose local maps appear in an ordinary sum.
Selector and edge width are bounded separately as in Lemma 8.1. -/
theorem antipodal_wire_identity (k : Type*) [Field k] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h * b ∧ 0 < h * b ∧ 1 ≤ K ∧
      BaseIdentity k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) K h ∧
      (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ) ∧
      ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
        2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ) := by
  classical
  let A := (2 : ℝ)^n * Real.sqrt (n+1)
  have hA : 1 ≤ A := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) _
    exact (Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let s₀ := ⌊A⌋₊ + 1
  have hs₀ : A < (s₀ : ℝ) := by
    simpa only [s₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
  have hupper : (s₀ : ℝ) ≤ 2 * A := by
    simp only [s₀, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hA), hA]
  let width (t : ℕ) := t * (B+1)
  have identities (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧
      (0 < t → ∀ h, BaseIdentity k (@start n) (@stop n) Prod.fst head
        (fun _ ↦ width t) (onEdge (width t * s₀)) K h) := by
    by_cases ht : 0 < t
    · have hw : 0 < width t := Nat.mul_pos ht (by omega)
      have hs : (width t : ℝ) * A < (width t * s₀ : ℕ) := by
        exact_mod_cast (mul_lt_mul_of_pos_left hs₀ (Nat.cast_pos.mpr hw))
      obtain ⟨K, hK, hid⟩ := uniform_base_identity (@start n) (@stop n) Prod.fst head
        (fun _ : Unit ↦ fun _ ↦ width t) (onEdge (width t * s₀))
        (fun _ ↦ strict_on_edge k n _ _ hs)
      exact ⟨K, hK, fun _ ↦ hid ()⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hid using identities
  obtain ⟨t, h, ht, hh, hsel⟩ := MotifWidths.exists_selector_block (B+1)
    (Fintype.card (Edge (n+1))) (by omega) K hη
  have hw : 0 < width t := Nat.mul_pos ht (by omega)
  have hbw : B ≤ width t :=
    (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ ht)
  refine ⟨width t, h, K t, width t * s₀, hbw.trans (Nat.le_mul_of_pos_left _ hh),
    Nat.mul_pos hh hw, hK t, hid t ht h, ?_, ?_⟩
  · change (MotifWidths.selectorBits _ _ _ : ℝ) ≤ η * (h * (t * (B+1)) : ℕ)
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using ((div_lt_iff₀ (by positivity)).mp hsel).le
  · intro σ
    have total : (∑ e, payload (onEdge (width t * s₀)) σ e) = h * (width t * s₀) := by
      unfold payload
      rw [Finset.sum_comm]
      simp [onEdge]
    rw [← Nat.cast_sum, total]
    push_cast
    change (h : ℝ) * ((width t : ℝ) * s₀) ≤ _
    calc
      _ ≤ (h : ℝ) * ((width t : ℝ) * (2 * A)) := by gcongr
      _ = _ := by dsimp [A]; ring

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePackets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The union bound counts at most `a*d^(a-1)` singleton destinations per label. -/
theorem singleton_count {n d : ℕ} (u : Label (n+1) d) :
    (singletons u).card ≤ (n+1) * d^n := by
  let agree (i : Fin (n+1)) := Finset.univ.filter (fun v : Label (n+1) d ↦ v i = u i)
  have h (i : Fin (n+1)) : (agree i).card = d^n := by
    simpa only [agree, Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ (u i))
  have hu : singletons u = Finset.univ.biUnion agree := by ext v; simp [singletons, agree]
  rw [hu]
  exact Finset.card_biUnion_le.trans (by simp [h])

/-- Padded singleton wires occupy at most the fraction `(n+1)/d` of all padded wires. -/
theorem singleton_fraction (n d S : ℕ) (hd : 0 < d) :
    (∑ u : Label (n+1) d, ((S * (singletons u).card : ℕ) : ℝ)) ≤
      (S * (d^(n+1))^2 : ℕ) * ((n+1 : ℕ) / (d : ℝ)) := by
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  calc
    _ ≤ ∑ _u : Label (n+1) d, ((S * ((n+1) * d^n) : ℕ) : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ by exact_mod_cast Nat.mul_le_mul_left S (singleton_count u)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
      push_cast
      rw [pow_succ (d : ℝ) n]
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']

/-- If each packet edge is charged to its unique coordinate and the singleton and
selector budgets are bounded as in Section 8.2, a minimizing coordinate satisfies (8.1). -/
theorem minimizing_coordinate {n : ℕ} (edge single : Fin (n+1) → ℝ) {P d η sel : ℝ}
    (hwidth : ∑ i, edge i ≤ 2 * Real.sqrt (n+1) * P)
    (hsingle : ∀ i, single i ≤ P * ((n+1)/d))
    (hsel : sel ≤ P * η) :
    ∃ i, (∀ j, edge i + single i ≤ edge j + single j) ∧
      edge i + single i + sel ≤ P * (2 / Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n+1) ↦ edge i + single i) Finset.univ_nonempty
  refine ⟨i, fun j ↦ hi j (Finset.mem_univ _), ?_⟩
  have lower := Finset.sum_le_sum (s := Finset.univ) hi
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hsingle j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib] at lower upper
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hroot : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hfirst : edge i + single i ≤ P*(2 / Real.sqrt (n+1) + (n+1)/d) := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n+1 by positivity)).mp
    calc
      _ ≤ _ := lower
      _ ≤ 2 * Real.sqrt (n+1) * P + (n+1)*(P*((n+1)/d)) := add_le_add hwidth upper
      _ = _ := by
        have hr : 2 * Real.sqrt (n+1) = (n+1) * (2 / Real.sqrt (n+1)) := by
          field_simp
          linarith only [hs]
        rw [hr]; ring
  linarith only [hfirst, hsel]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The packet incidences occupy at most all padded slots. -/
theorem packet_count (n d blocks b : ℕ) :
    Fintype.card (Packet n d blocks) * (2^n*b) ≤ padded n d blocks b := by
  classical
  have hi := Fintype.card_congr (packetEquiv n d blocks b)
  have cardTail : Fintype.card ((Fin n → Bool) × Fin b) = 2^n*b := by simp
  change _ = Fintype.card ((Packet n d blocks) × ((Fin n → Bool) × Fin b)) at hi
  rw [Fintype.card_prod (Packet n d blocks) _] at hi
  rw [cardTail] at hi
  rw [← hi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Label (n+1) d × Label (n+1) d ↦
    ∀ i, p.1 i ≠ p.2 i)
  change Fintype.card (FullPair (n+1) d) ≤ _ at h
  simpa only [padded, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_comm]
    using Nat.mul_le_mul_right (blocks*b) h

/-- The global cut and selector budget (8.1), for the actual enumerated packets and
singleton pairs. The two per-packet hypotheses are exactly the bounds of Lemma 8.1. -/
theorem coordinate_budget (n d blocks b : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (w : Packet n d blocks → Edge (n+1) → ℝ) (sel : Packet n d blocks → ℝ)
    (hw : ∀ p, ∑ e, w p e ≤ 2*2^n*Real.sqrt (n+1)*b)
    (hs : ∀ p, sel p ≤ η*b) :
    ∃ i, (∀ j, edgeLoad w i + singletonLoad n d blocks b i ≤
        edgeLoad w j + singletonLoad n d blocks b j) ∧
      edgeLoad w i + singletonLoad n d blocks b i + ∑ p, sel p ≤
        padded n d blocks b * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  have packetBits : (Fintype.card (Packet n d blocks) : ℝ) * (2^n*b) ≤ padded n d blocks b :=
    by exact_mod_cast packet_count n d blocks b
  have edgeSum : (∑ i, edgeLoad w i) ≤ 2 * Real.sqrt (n+1) * padded n d blocks b := by
    unfold edgeLoad
    rw [Finset.sum_comm]
    simp_rw [← Fintype.sum_prod_type_right]
    apply (Finset.sum_le_sum fun p _ ↦ hw p).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = 2 * Real.sqrt (n+1) * ((Fintype.card (Packet n d blocks) : ℝ) * (2^n*b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left packetBits (by positivity)
  have single (i : Fin (n+1)) : (singletonLoad n d blocks b i : ℝ) ≤
      padded n d blocks b * ((n+1)/(d : ℝ)) := by
    unfold singletonLoad
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum (fun u _ ↦ ?_)).trans
      (by simpa only [Nat.cast_add, Nat.cast_one, padded] using singleton_fraction n d (blocks*b) hd)
    exact_mod_cast Nat.mul_le_mul_left (blocks*b) (Finset.card_filter_le _ _)
  have selectors : (∑ p, sel p) ≤ padded n d blocks b * η := by
    apply (Finset.sum_le_sum (fun p _ ↦ hs p)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hone : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have hb : (b:ℝ) ≤ 2^n*b := le_mul_of_one_le_left (Nat.cast_nonneg b) hone
    calc
      _ = (Fintype.card (Packet n d blocks) : ℝ) * b * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans packetBits) hη
  exact minimizing_coordinate (edgeLoad w) (fun i ↦ singletonLoad n d blocks b i)
    edgeSum single selectors

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTableSpecialization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.WireTensor VPVNP.MotifBase MvPolynomial
open scoped BigOperators Classical

variable {n b h K s : ℕ} {R : Type*} [CommRing R]

private theorem targetCoeff_cast (a : ∀ v, DemandBasis n b h v) :
    (Int.castRingHom R) (targetCoeff a) =
      (binaryWires (k := R) (@start n) (@stop n) (fun _ => h*b)).coeff a := by
  rw [targetCoeff, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all

private theorem local_eq_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    @applyLocal R (Vertex (n+1)) _ _ (SupplyBasis s u) (DemandBasis n b h)
      (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).finiteBasis
      (fun v i z => x ⟨u,v,i,z⟩) (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).coeff a = term x u a :=
  applyLocal_wireNetwork Prod.fst head (fun e => Fin (2 ^ payload (onEdge s) u.2 e))
    (C := DemandBasis n b h) (fun v i z => x ⟨u,v,i,z⟩) a

set_option backward.isDefEq.respectTransparency false in
/-- Naming the tuple loses none of the local-map data in the base identity. -/
theorem exists_validTables_iff :
    (∃ x : TableEntry n b h K s → R, ValidTables x) ↔
      BaseIdentity R (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun u v a z => x ⟨u,v,a,z⟩, ?_⟩
    funext a
    rw [Finset.sum_apply, ← targetCoeff_cast (R := R) (b := b) (h := h) a]
    have heq := hx a
    rw [heq]
    apply Finset.sum_congr _ (fun u _ => (local_eq_term x u a).symm)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)
  · rintro ⟨L,hL⟩
    let x : TableEntry n b h K s → R := fun i => L i.1 i.2.1 i.2.2.1 i.2.2.2
    refine ⟨x, fun a => ?_⟩
    have he := congrFun hL a
    rw [targetCoeff_cast (R := R), he, Finset.sum_apply]
    apply Finset.sum_congr _ (fun u _ => local_eq_term x u a)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalDeclarationBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical BigOperators

/-- Counting the individual retained bit slots that change the coordinate
is exactly the singleton load defined by counting destinations per source. -/
theorem singleSlot_cross_sum (n d blocks width : ℕ) (j : Fin (n+1)) :
    (∑ z : SingleSlot n d blocks width, (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) =
      singletonLoad n d blocks width j := by
  let single (p : Label (n+1) d × Label (n+1) d) := ¬∀ i, p.1 i ≠ p.2 i
  let cost (p : Label (n+1) d × Label (n+1) d) := (blocks*width) * (decide (p.1 j ≠ p.2 j)).toNat
  change (∑ z : {p // single p} × Fin (blocks*width), (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) = _
  rw [Fintype.sum_prod_type]
  change (∑ p : {p // single p}, ∑ _ : Fin (blocks*width), (decide (p.val.1 j ≠ p.val.2 j)).toNat) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ z : {p // single p}, cost z.val) = _
  rw [← Finset.sum_subtype (p := single) (Finset.univ.filter single) (fun _ => by simp) cost,
    Finset.sum_filter, Fintype.sum_prod_type]
  unfold singletonLoad
  apply Finset.sum_congr rfl
  intro u _
  have hc : ((singletons u).filter fun v => u j ≠ v j).card =
      ∑ v ∈ singletons u, if u j ≠ v j then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun v : Label (n+1) d => u j ≠ v j) (singletons u)).symm
  rw [hc, Finset.mul_sum, singletons, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  change (if single (u,v) then cost (u,v) else 0) =
    (if ∃ i, v i = u i then blocks*width*(if u j ≠ v j then 1 else 0) else 0)
  have hs : single (u,v) ↔ ∃ i, v i = u i := by simp [single, eq_comm]
  by_cases ha : single (u,v)
  · rw [ite_eq_left ha, ite_eq_left (hs.mp ha)]
    by_cases he : u j = v j <;> simp [cost, he]
  · rw [ite_eq_right ha, ite_eq_right (mt hs.mpr ha)]

variable {n d blocks K h : ℕ}

/-- The width computed by the physical declaration is the sum of the actual
selected edge load and the retained singleton load. -/
theorem cutWidth_eq_load (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    (cutWidth b s select j : ℝ) =
      edgeLoad (fun p e => (payload (onEdge s) (select p).2 e : ℝ)) j + singletonLoad n d blocks (h*b) j := by
  unfold cutWidth
  rw [Fintype.sum_sum_type]
  simp only [crossCount, singleSlot_cross_sum, edgeLoad, Nat.cast_add, Nat.cast_sum]

/-- Equation (8.1) for the grouping coordinate in the unique passing physical
declaration, including one fixed selector encoding per packet. -/
theorem chosen_coordinate_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ)) :
    (cutWidth b s select (chosen b s select) : ℝ) +
        ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := coordinate_budget n d blocks (h*b) hd hη
    (fun p e => (payload (onEdge s) (select p).2 e : ℝ))
    (fun _ => (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ))
    (fun p => hwidth (select p).2) (fun _ => hsel)
  rw [← cutWidth_eq_load b s select i] at hi
  have hm : cutWidth b s select (chosen b s select) ≤ cutWidth b s select i := firstMinimum_le _ i
  exact (add_le_add_left (Nat.cast_le.mpr hm) _).trans hi

/-- Every field admits arbitrarily large block widths and ordinary antipodal
packet identities whose true selectors satisfy the physical declaration budget
for every positive alphabet size and every block count. -/
theorem exists_identity_with_chosen_budget (F : Type*) [Field F] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h ∧
      ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
        (cutWidth b s select (chosen b s select) : ℝ) +
          ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
        padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hident, hsel, hw⟩ := antipodal_wire_identity F n B η hη
  exact ⟨b, h, K, s, hB, hb, hK, hident,
    fun _ _ hd select => chosen_coordinate_budget b s select hd hη.le hw hsel⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalPublicContraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d m b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type} [Fintype A] [DecidableEq A]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]

/-- All fields admit fixed physical cube tables at arbitrarily large block
widths, with the actual least-minimizing declaration satisfying (8.1) for
every selector path and every positive product alphabet. -/
theorem exists_physical_tables (E : Type*) [Field E] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      ∃ table : TableEntry n b h K s → E, ValidTables table ∧
        ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
          (cutWidth b s select (chosen b s select) : ℝ) +
            ∑ _p : Packet n d blocks,
              (VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
            padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hid, hbudget⟩ := exists_identity_with_chosen_budget E n B η hη
  obtain ⟨table, htable⟩ := exists_validTables_iff.mpr hid
  exact ⟨b, h, K, s, hB, hb, hK, table, htable, hbudget⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFixedCube
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial

/-- The cube can be selected at any prescribed minimum width. -/
theorem exists_fixedCube (K : Type*) [Field K] (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b := by
  obtain ⟨power,η,hη,hscale⟩ := TeamScales.exists_cube_dimension
  let pred := 2^power-1
  have hd : pred+1 = 2^power := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨b,h,copies,width,hmin,hpos,hcopies,table,valid,cost⟩ :=
    exists_physical_tables K pred minimum η hη
  exact ⟨⟨power,pred,hd,η,hη,hscale,b,h,copies,width,hpos,hcopies,table,valid,cost⟩,hmin⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

theorem solution : type_of% @OAI.Computability.BorderVNP.Diagonal.exists_fixedCube := @OAI.Computability.BorderVNP.Diagonal.exists_fixedCube
