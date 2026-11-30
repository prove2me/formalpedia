-- Prove2me | solution 1 for GlobalTheory.UnfoldingCompare.eq_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:56.792477+00:00
-- url     : https://prove2.me/submissions/f8c20821-2420-4e94-bbf8-e61f7861489d

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Theorems.hex_f6.hex_9d.Thm_GlobalTheory_UnfoldingCompare_mat_injective
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_UnfoldingCompare_exists_frame_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.UnfoldingCompare
theorem _root_.solution (hc : P' + Q' + 1 = P + Q) {x : Fin P ⊕ Fin Q → ℂ}
    (hx : star x ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ x ≠ 0) {C : Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ}
    (h1 : Cᴴ * Formalism.UG.Jpq P Q * C = Formalism.UG.Jpq P' Q') (h2 : (Cᴴ * Formalism.UG.Jpq P Q) *ᵥ x = 0)
    {g h : UpqT P Q} (eC : UpqT.mat g * C = UpqT.mat h * C) (ex : UpqT.mat g *ᵥ x = UpqT.mat h *ᵥ x) :
    g = h := by
  obtain ⟨N, B, -, hN, -⟩ := exists_frame_inv hc hx h1 h2
  apply mat_injective
  have : UpqT.mat g * fromCols C (replicateCol Unit x) = UpqT.mat h * fromCols C (replicateCol Unit x) := by
    rw [mul_fromCols, mul_fromCols, eC, ← replicateCol_mulVec, ← replicateCol_mulVec, ex]
  rw [← Matrix.mul_one (UpqT.mat g), ← Matrix.mul_one (UpqT.mat h), ← hN, ← Matrix.mul_assoc, this,
    Matrix.mul_assoc]
end GlobalTheory.UnfoldingCompare
