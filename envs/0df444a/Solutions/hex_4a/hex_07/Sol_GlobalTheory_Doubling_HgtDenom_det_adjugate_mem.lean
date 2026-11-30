-- Prove2me | solution 1 for GlobalTheory.Doubling.HgtDenom.det_adjugate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:29.334129+00:00
-- url     : https://prove2.me/submissions/636ae727-74d3-4705-9fb2-9625d1465166

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Doubling GlobalTheory.Doubling.HgtDenom
namespace GlobalTheory.Doubling.HgtDenom
theorem _root_.solution {A : Type} [CommRing A] (S : Subring A) {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S ∧ ∀ i j, M.adjugate i j ∈ S := by
  let M' : Matrix (Fin n) (Fin n) S := fun i j => ⟨M i j, hM i j⟩
  have e : M = S.subtype.mapMatrix M' := rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [e, ← RingHom.map_det]; exact (M'.det).2
  · rw [e, ← RingHom.map_adjugate]; exact (M'.adjugate i j).2
end GlobalTheory.Doubling.HgtDenom
