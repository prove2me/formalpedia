-- Prove2me | solution 1 for LPCA.coordinatePrimeStructureTheorem
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-13T15:58:49.998159+00:00
-- url     : https://prove2.me/submissions/32bd04ca-a9de-423b-9969-6c3c6525bca8

import Definitions.hex_5b.hex_33.Def_LPCA_CoordinatePrimeStructure_Target_Defs
import Definitions.hex_a5.hex_6a.Def_LPCA_CoordinatePrimeStructure_Equiv_Defs
import Definitions.hex_20.hex_75.Def_LPCA_Solutions_LPCA_CoordinateBooleanDiagram_SixTwo20261211_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory TensorProduct

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem solution (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ) :
    ∃ Φ : supportCohomologyField k K (coordinateCechSupport U) q ≃ₗ[k]
        coordinateTensorTargetModule k K U q,
      (∀ (s : MvPolynomial {v : V // v ∉ U} k)
          (x : supportCohomologyField k K (coordinateCechSupport U) q),
        Φ (MvPolynomial.rename (coordinateComplementEmbedding U) s • x) = s • Φ x) ∧
      (∀ a : V → ℤ, (∃ v ∈ U, a v < 0) →
        supportCohomologyPiece k rank K (coordinateCechSupport U) a q = ⊥) ∧
      (∀ (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ),
        (supportCohomologyPiece k rank K (coordinateCechSupport U)
            (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q).map Φ.toLinearMap =
          coordinateTensorTargetPiece k rank K U q c b) ∧
      (∀ (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ),
        Nonempty (supportCohomologyPiece k rank K (coordinateCechSupport U)
            (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q ≃ₗ[k]
          supportCohomologyPiece k ((coordinateComplementEmbedding U).trans rank)
            (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q)) ∧
      (∀ (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U) (hu : u.1 ∈ A)
          (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A),
        Φ ((MvPolynomial.X u.1 : MvPolynomial V k) •
            Φ.symm (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩
              (h ⊗ₜ[k] m))) =
          DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩
            (h ⊗ₜ[k] coordinateMonomialMul k U A A u (Finset.insert_eq_of_mem hu) m)) ∧
      (∀ (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U) (_hu : u.1 ∉ A)
          (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A),
        Φ ((MvPolynomial.X u.1 : MvPolynomial V k) •
            Φ.symm (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩
              (h ⊗ₜ[k] m))) =
          DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
            ⟨insert u.1 A, Set.mem_Iic.mpr (Finset.insert_subset u.2 (Set.mem_Iic.mp hA))⟩
            (coordinateAttachmentMap k K U A (insert u.1 A) (Finset.subset_insert u.1 A) q h ⊗ₜ[k]
              coordinateMonomialMul k U A (insert u.1 A) u rfl m)) ∧
      (∀ (A : Finset V) (u v : V),
        coordinateAttachmentMap k K U A (insert u A) (Finset.subset_insert u A) q ≫
            coordinateAttachmentMap k K U (insert u A) (insert u (insert v A))
              (Finset.insert_subset_insert u (Finset.subset_insert v A)) q =
          coordinateAttachmentMap k K U A (insert v A) (Finset.subset_insert v A) q ≫
            coordinateAttachmentMap k K U (insert v A) (insert u (insert v A))
              (Finset.subset_insert u (insert v A)) q) := by
  refine ⟨coordinateStructureEquiv k rank K U q,
    coordinateStructureEquiv_rename_smul k rank K U q,
    coordinateStructure_piece_negative k rank K U q,
    coordinateStructureEquiv_piece k rank K U q,
    coordinateStructure_piece_equiv k rank K U q,
    fun u A hA hu h m => coordinateStructureEquiv_uninverted_action_mem k rank K U q u A hA hu h m,
    fun u A hA _ h m => coordinateStructureEquiv_uninverted_action k rank K U q u A hA h m,
    fun A u v => coordinateAttachmentMap_square k K U A _ _ _ _ _ _ _ q⟩

