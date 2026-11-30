-- Prove2me | solution 1 for GlobalTheory.TamOne.frame_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:02:42.99643+00:00
-- url     : https://prove2.me/submissions/61af539a-cfce-4dac-a3e8-1dbf2bef39c8

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_af.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_TamOne_frame_col_mem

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
noncomputable section
open GlobalTheory GlobalTheory.TamOne
variable {A : Type} [CommRing A] {r : ℕ}
variable (S : Subring A) (P : (Fin r → A) → Prop) (h : GL (Fin r) A)
namespace GlobalTheory.TamOne
theorem _root_.solution (hP : ∀ z, P z ↔ ∀ i, ((h⁻¹).1 *ᵥ z) i ∈ S) (X : Matrix (Fin r) (Fin r) A)
    (hX : ∀ y, P y ↔ P (X *ᵥ y)) (i j : Fin r) : ((h⁻¹).1 * X * h.1) i j ∈ S := by
  have h2 := (hP _).1 ((hX _).1 (frame_col_mem S P h hP j)) i
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h2
end GlobalTheory.TamOne
