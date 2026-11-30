-- Prove2me | solution 1 for GlobalTheory.TypeDim.Coset.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:59.588823+00:00
-- url     : https://prove2.me/submissions/9a1a0f76-d7c8-43df-999c-4301976efec1

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
import Definitions.hex_28.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.Coset
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.TypeDim.Coset
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝒪[k]) (B : GL (Fin n) 𝓀[k])
    (h : ∀ i j, IsLocalRing.residue 𝒪[k] (M i j) = B.val i j) : ∃ u : GL (Fin n) 𝒪[k], u.val = M := by
  have hM : (IsLocalRing.residue 𝒪[k]).mapMatrix M = B.val := Matrix.ext fun i j => h i j

  have hdet : IsUnit M.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, hM]
    exact (Matrix.isUnits_det_units B).ne_zero
  exact ⟨(M.isUnit_iff_isUnit_det.mpr hdet).unit, rfl⟩
end GlobalTheory.TypeDim.Coset
