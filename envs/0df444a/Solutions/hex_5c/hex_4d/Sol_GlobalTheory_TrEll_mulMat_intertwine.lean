-- Prove2me | solution 1 for GlobalTheory.TrEll.mulMat_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:59.447367+00:00
-- url     : https://prove2.me/submissions/8eeb08da-2141-4502-818d-8098bb1a45b8

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_b7.hex_c7.Thm_GlobalTheory_TrEll_matrix_ext_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.TrEll
theorem _root_.solution {φ φ' : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)}
    (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) (c : k ⊗[F] Fld P) (hc : ∀ y, G *ᵥ φ y = φ' (c * y))
    (u : k ⊗[F] Fld P) : G * mulMat φ u = mulMat φ' u * G := by
  refine matrix_ext_mulVec fun v => ?_
  obtain ⟨y, rfl⟩ := φ.surjective v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec, hc, hc, mulMat_mulVec, mul_left_comm]
end GlobalTheory.TrEll
