-- Prove2me | solution 2 for GlobalTheory.T.doublingNorm_det_inertPlace_lattice_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:44:22.83701+00:00
-- url     : https://prove2.me/submissions/6db8c02e-9e39-446f-aba0-8d18218b0fe0

import Mathlib
import Definitions.hex_69.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetInertPlaceLatticeLength
import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_62.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetInertPlaceLatticeLengthStatement
import Theorems.hex_e6.hex_04.Thm_GlobalTheory_InertLatLength_absEv_det_eq_of_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (hJ : IsHermND σ J) (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (v : HeightOneSpectrum (𝓞 F)), ∀ P : HeightOneSpectrum (𝓞 E), IsInertUnder v P → ∀ (g : GLoc σ J v) (α : GL (Fin n) (Fv F v ⊗[F] E)), (∀ y : Fin n → Fv F v ⊗[F] E, (y ∈ latLoc F L v ∧ y ∈ latMoved σ J L v g) ↔ ∃ x ∈ latLoc F L v, y = α.1 *ᵥ x) → ∃ l : ℕ, latLength σ J L v g = l ∧ absEv F E v (Matrix.GeneralLinearGroup.det α) = ((Ideal.absNorm P.asIdeal : ℕ) : ℝ≥0) ^ (-(l : ℤ)) := by
  first | exact @GlobalTheory.InertLatLength.absEv_det_eq_of_inert | exact GlobalTheory.InertLatLength.absEv_det_eq_of_inert | (intros; apply GlobalTheory.InertLatLength.absEv_det_eq_of_inert <;> assumption)
end _root_.GlobalTheory.T
