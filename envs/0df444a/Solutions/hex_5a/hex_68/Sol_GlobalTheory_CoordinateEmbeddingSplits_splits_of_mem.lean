-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.splits_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:22:02.339271+00:00
-- url     : https://prove2.me/submissions/2f58406b-f2c2-467f-a489-f4334bf8ea23

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Theorems.hex_15.hex_a4.Thm_GlobalTheory_CoordinateEmbeddingSplits_splits_adjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CoordinateEmbeddingSplits
theorem _root_.solution : ∀ p ∈ Algebra.adjoin ℂ (coeffs E n), Splits (Algebra.adjoin ℂ (coeffs E n)) p := by
  refine splits_adjoin _ ?_
  rintro _ ⟨τ, i, j, rfl⟩
  refine ⟨Fin n, inferInstance, fun l x => (cEmb τ x.val).val i l, fun l x => (cEmb τ x.val).val l j,
    fun l => ⟨Algebra.subset_adjoin ⟨τ, i, l, rfl⟩, Algebra.subset_adjoin ⟨τ, l, j, rfl⟩⟩, fun x k => ?_⟩
  change (cEmb τ (x.val * k.val)).val i j = _
  rw [map_mul, Units.val_mul, Matrix.mul_apply]
end GlobalTheory.CoordinateEmbeddingSplits
