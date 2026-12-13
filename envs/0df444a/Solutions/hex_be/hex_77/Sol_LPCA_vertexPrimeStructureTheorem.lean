-- Prove2me | solution 1 for LPCA.vertexPrimeStructureTheorem
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-13T20:08:52.577902+00:00
-- url     : https://prove2.me/submissions/761f9802-382f-4d61-9201-25a43ccefd1d

import Definitions.hex_ea.hex_9b.Def_LPCA_VertexPrimeStructure_Equiv_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory TensorProduct

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem solution (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ) :
    ∃ Φ : supportCohomologyField k K (vertexSupport i) q ≃ₗ[k]
        vertexTensorTargetModule k K i q,
      (∀ (s : MvPolynomial {v : V // v ≠ i} k)
          (x : supportCohomologyField k K (vertexSupport i) q),
        Φ (MvPolynomial.rename (complementEmbedding i) s • x) = s • Φ x) ∧
      (∀ (b : {v : V // v ≠ i} → ℤ) (x : supportCohomologyField k K (vertexSupport i) q),
        x ∈ supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i 0 b) q ↔
          ∃ d ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
              (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q,
            Φ x = ((d, 0) : deletionSupportField k K i q ×
              (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k))) ∧
      (∀ (n : ℕ) (b : {v : V // v ≠ i} → ℤ)
          (x : supportCohomologyField k K (vertexSupport i) q),
        x ∈ supportCohomologyPiece k rank K (vertexSupport i)
            (extendVertexDegree i ((n : ℤ) + 1) b) q ↔
          ∃ l ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
              (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q,
            Φ x = ((0, l ⊗ₜ[k] positivePolynomialMonomial k n) : deletionSupportField k K i q ×
              (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k))) ∧
      (∀ a : V → ℤ, a i < 0 →
        supportCohomologyPiece k rank K (vertexSupport i) a q = ⊥) ∧
      (∀ b : {v : V // v ≠ i} → ℤ,
        Nonempty (supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i 0 b) q ≃ₗ[k]
          supportCohomologyPiece k ((complementEmbedding i).trans rank)
            (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q)) ∧
      (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), 1 ≤ c →
        Nonempty (supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i c b) q ≃ₗ[k]
          supportCohomologyPiece k ((complementEmbedding i).trans rank)
            (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q)) :=
  ⟨CanonicalVertex.vertexStructureEquiv k rank K i q,
    CanonicalVertex.vertexStructureEquiv_rename_smul k rank K i q,
    CanonicalVertex.vertexStructureEquiv_mem_zero k rank K i q,
    CanonicalVertex.vertexStructureEquiv_mem_positive k rank K i q,
    fun a ha => negativeDegreeVertexSupportPiece_eq_bot k rank K i a q ha,
    CanonicalVertex.vertexStructure_piece_zero_equiv k rank K i q,
    fun c b hc => CanonicalVertex.vertexStructure_piece_positive_equiv k rank K i q c hc b⟩
