-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.dual_of_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:18.314505+00:00
-- url     : https://prove2.me/submissions/f063370a-6ab8-4b2b-bf49-8dc960d62aa1

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (hA : Agree δ M p) (w : (D.s.atP p).Ep) :
    (∀ y ∈ (D.s.atP p).O, (D.s.atP p).psiE (w * y) = 1) ↔ w * algebraMap _ _ (δ p) ∈ (D.s.atP p).O := by
  obtain ⟨-, hδ, -, hO, hpsi, -⟩ := hA
  rw [← hO, ← (M p).L.additive_character_dual_ring]
  have e2 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hδ, map_one]
  refine forall₂_congr fun y _ => ?_
  have e : w * algebraMap _ _ (δ p) * y * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p)⁻¹ = w * y := by
    linear_combination (w * y) * e2
  rw [hpsi, e, AddChar.map_neg_eq_inv, inv_eq_one]
end Formalism.MainNotions.BridgeLemma
