-- Prove2me | solution 1 for P06_AffineMinimumQueryRankAndQuotientFibers
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T11:05:51.988343+00:00
-- url     : https://prove2.me/submissions/cdee71c4-3996-48c7-a9e4-ee13805dcadd

import Definitions.hex_9f.hex_92.Def_P06_AffineQueryRankAffine

open Finset

namespace AffineRank

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {n m : ℕ}

/-- Core lower bound: free equality components of a legal system form a
zero-sum support packing. -/
theorem minimumResidualQueryRank_lower (A : Fin n → Fin m → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
      zeroSumPackingNumber A ≤ minimumResidualQueryRank A := by
  classical
  unfold minimumResidualQueryRank
  rcases Nat.find_spec (exists_legalResidualQueryRank A) with
    ⟨E, P, hlegal, hcost⟩
  have hdim := legalResidual_finrank_le_zeroSumPackingNumber A E P hlegal
  calc
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        zeroSumPackingNumber A ≤
      Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        Module.finrank (ZMod 2) (paritySystemSubmodule E P) :=
      Nat.sub_le_sub_left hdim _
    _ = Nat.find (exists_legalResidualQueryRank A) := hcost

/-- Core upper bound: a maximum packing yields an actual legal parity system. -/
theorem minimumResidualQueryRank_upper (A : Fin n → Fin m → ZMod 2) :
    minimumResidualQueryRank A ≤
      Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        zeroSumPackingNumber A := by
  classical
  obtain ⟨F, hF, hcard⟩ := exists_max_zeroSumPacking A
  obtain ⟨hlegal, hdim⟩ := packingBlockResidual_legal A F hF
  unfold minimumResidualQueryRank
  apply Nat.find_min' (exists_legalResidualQueryRank A)
  refine ⟨packingBlockEdges F, packingOutsidePins F, hlegal, ?_⟩
  simp [residualQueryRank, hdim, hcard]

theorem minimumResidualQueryRank_eq (A : Fin n → Fin m → ZMod 2) :
    minimumResidualQueryRank A =
      Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        zeroSumPackingNumber A :=
  le_antisymm (minimumResidualQueryRank_upper A)
    (minimumResidualQueryRank_lower A)

theorem matrixAction_rank_nullity (A : Fin n → Fin m → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) +
      Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (matrixActionLinearMap A)
  simpa [Nat.add_comm, Module.finrank_fintype_fun_eq_card] using h

theorem matrixAction_kernel_finrank (A : Fin n → Fin m → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) =
      n - Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)) := by
  have h := matrixAction_rank_nullity A
  exact (Nat.add_sub_cancel_right
    (Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)))
    (Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)))).symm.trans
      (congrArg (fun d : ℕ =>
        d - Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A))) h)

theorem minimumResidualQueryRank_eq_n_sub_rank_sub_Z
    (A : Fin n → Fin m → ZMod 2) :
    minimumResidualQueryRank A =
      n - Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)) -
        zeroSumPackingNumber A := by
  rw [minimumResidualQueryRank_eq, matrixAction_kernel_finrank]

/-- Translating legal systems preserves the Nat.find minimum. -/
theorem minimumAffineResidualQueryRank_eq_minimumResidualQueryRank
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b) :
    minimumAffineResidualQueryRank A b x₀ hx₀ = minimumResidualQueryRank A := by
  classical
  unfold minimumAffineResidualQueryRank minimumResidualQueryRank
  apply Nat.find_congr'
  intro k
  constructor
  · rintro ⟨E, P, hlegal, hcost⟩
    exact ⟨E, P, (affineLegalResidualSpace_iff A b x₀ hx₀ E P).mp hlegal, hcost⟩
  · rintro ⟨E, P, hlegal, hcost⟩
    exact ⟨E, P, (affineLegalResidualSpace_iff A b x₀ hx₀ E P).mpr hlegal, hcost⟩

theorem minimumAffineResidualQueryRank_eq_n_sub_rank_sub_Z
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b) :
    minimumAffineResidualQueryRank A b x₀ hx₀ =
      n - Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)) -
        zeroSumPackingNumber A := by
  rw [minimumAffineResidualQueryRank_eq_minimumResidualQueryRank A b x₀ hx₀,
    minimumResidualQueryRank_eq_n_sub_rank_sub_Z]

/-- Quotient-coordinate queries attain every answer in the `k`-coordinate
codomain. -/
theorem affineResidualCoordinateQuery_surjective
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (hlegal : LegalResidualSpace A E P) :
    Function.Surjective (affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal) := by
  classical
  let B := Module.finBasisOfFinrankEq (ZMod 2)
    ((LinearMap.ker (matrixActionLinearMap A)) ⧸
      residualKernelSubmodule A E P)
    (residualQuotientQuery_finrank A E P hlegal)
  intro y
  obtain ⟨q, hq⟩ := B.repr.surjective y
  obtain ⟨k, hk⟩ := (residualKernelSubmodule A E P).mkQ_surjective q
  refine ⟨(affineSolutionKernelEquiv A b x₀ hx₀).symm k, ?_⟩
  change B.repr (affineResidualQuery A b x₀ hx₀ E P
    ((affineSolutionKernelEquiv A b x₀ hx₀).symm k)) = y
  rw [show affineResidualQuery A b x₀ hx₀ E P
      ((affineSolutionKernelEquiv A b x₀ hx₀).symm k) = q by
        simp [affineResidualQuery, residualQuotientQuery, hk]]
  exact hq

theorem affineResidualCoordinateQuery_fiber
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (hlegal : LegalResidualSpace A E P)
    (x y : AffineMatrixSolutionSet A b) :
    affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal x =
      affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal y ↔
    affineResidualQuery A b x₀ hx₀ E P x = affineResidualQuery A b x₀ hx₀ E P y := by
  let B := Module.finBasisOfFinrankEq (ZMod 2)
    ((LinearMap.ker (matrixActionLinearMap A)) ⧸
      residualKernelSubmodule A E P)
    (residualQuotientQuery_finrank A E P hlegal)
  change B.repr (affineResidualQuery A b x₀ hx₀ E P x) =
      B.repr (affineResidualQuery A b x₀ hx₀ E P y) ↔
    affineResidualQuery A b x₀ hx₀ E P x =
      affineResidualQuery A b x₀ hx₀ E P y
  exact ⟨fun h => B.repr.injective h, fun h => congrArg B.repr h⟩

theorem affineResidualQuery_fiber
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (x y : AffineMatrixSolutionSet A b) :
    affineResidualQuery A b x₀ hx₀ E P x =
      affineResidualQuery A b x₀ hx₀ E P y ↔
    ((affineSolutionKernelEquiv A b x₀ hx₀ x) -
      (affineSolutionKernelEquiv A b x₀ hx₀ y) :
        LinearMap.ker (matrixActionLinearMap A)) ∈ residualKernelSubmodule A E P := by
  exact residualQuotientQuery_fiber A E P
    (affineSolutionKernelEquiv A b x₀ hx₀ x)
    (affineSolutionKernelEquiv A b x₀ hx₀ y)

end AffineRank

/-- The explicit-witness affine formula, together with the realization and
fiber structure of its quotient-coordinate queries. -/
theorem solution {n m : ℕ} (A : Fin n → Fin m → ZMod 2)
    (b : Fin m → ZMod 2) (x₀ : Fin n → ZMod 2)
    (hx₀ : AffineRank.matrixActionLinearMap A x₀ = b) :
    AffineRank.minimumAffineResidualQueryRank A b x₀ hx₀ =
      n - Module.finrank (ZMod 2)
          (LinearMap.range (AffineRank.matrixActionLinearMap A)) -
        AffineRank.zeroSumPackingNumber A ∧
    (∀ E P,
      AffineRank.AffineLegalResidualSpace A b x₀ E P ↔
        AffineRank.LegalResidualSpace A E P) ∧
    (∀ E P (hlegal : AffineRank.LegalResidualSpace A E P),
      Function.Surjective
        (AffineRank.affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal)) ∧
    (∀ E P (hlegal : AffineRank.LegalResidualSpace A E P)
      (x y : AffineRank.AffineMatrixSolutionSet A b),
      AffineRank.affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal x =
          AffineRank.affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal y ↔
        ((AffineRank.affineSolutionKernelEquiv A b x₀ hx₀ x) -
          (AffineRank.affineSolutionKernelEquiv A b x₀ hx₀ y) :
            LinearMap.ker (AffineRank.matrixActionLinearMap A)) ∈
          AffineRank.residualKernelSubmodule A E P) := by
  refine ⟨AffineRank.minimumAffineResidualQueryRank_eq_n_sub_rank_sub_Z
      A b x₀ hx₀, ?_, ?_, ?_⟩
  · intro E P
    exact AffineRank.affineLegalResidualSpace_iff A b x₀ hx₀ E P
  · intro E P hlegal
    exact AffineRank.affineResidualCoordinateQuery_surjective A b x₀ hx₀
      E P hlegal
  · intro E P hlegal x y
    exact (AffineRank.affineResidualCoordinateQuery_fiber A b x₀ hx₀ E P
      hlegal x y).trans
        (AffineRank.affineResidualQuery_fiber A b x₀ hx₀ E P x y)

#print axioms solution
