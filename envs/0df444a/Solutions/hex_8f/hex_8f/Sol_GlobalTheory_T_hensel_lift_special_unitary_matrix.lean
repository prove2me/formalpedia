-- Prove2me | solution 1 for GlobalTheory.T.hensel_lift_special_unitary_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:02:49.662327+00:00
-- url     : https://prove2.me/submissions/6a2981b0-eed8-4edd-aecd-0454c3e293df

import Mathlib
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_9f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrixStatement
import Theorems.hex_e8.hex_23.Thm_GlobalTheory_HenselSU_hensel_special_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] (c : R →+* R), (∀ x, c (c x) = x) → ∀ (I : Ideal R), (∀ x ∈ I, c x ∈ I) → IsAdicComplete I R → ∀ w : R, w + c w = 1 → ∀ (r : ℕ) (g : Matrix (Fin r) (Fin r) R), (∀ a b, ((g.map c)ᵀ * g - 1) a b ∈ I) → g.det - 1 ∈ I → ∃ g' : Matrix (Fin r) (Fin r) R, (g'.map c)ᵀ * g' = 1 ∧ g'.det = 1 ∧ ∀ a b, g' a b - g a b ∈ I := by
  first | exact @GlobalTheory.HenselSU.hensel_special_unitary | exact GlobalTheory.HenselSU.hensel_special_unitary | (intros; apply GlobalTheory.HenselSU.hensel_special_unitary <;> assumption)
end _root_.GlobalTheory.T
