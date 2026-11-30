-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.continuous_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:34:41.351022+00:00
-- url     : https://prove2.me/submissions/02ddaa88-b66c-45fa-8142-d1094e930ae6

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
variable {n P Q : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
namespace SignFrame
theorem _root_.solution (F : SignFrame ε P Q) : Continuous F.mulEquiv.symm := by
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ →* GL (Fin P ⊕ Fin Q) ℂ :=
    Units.map (Matrix.reindexAlgEquiv ℂ ℂ F.e.symm).toMulEquiv.toMonoidHom
  have hu : Continuous u := Continuous.units_map _ (continuous_id.matrix_reindex F.e.symm F.e.symm)
  have h : ∀ a : UJ ε, (F.mulEquiv.symm a : Formalism.UG.Upq P Q).1 = u a.1 := by
    intro a
    obtain ⟨g, rfl⟩ := F.mulEquiv.surjective a
    rw [MulEquiv.symm_apply_apply]
    exact Units.ext ((Matrix.reindex F.e F.e).symm_apply_apply _).symm
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun a : UJ ε => (F.mulEquiv.symm a : Formalism.UG.Upq P Q)) = fun a => u a.1 :=
    funext h
  exact this ▸ hu.comp continuous_subtype_val
end SignFrame
end GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
