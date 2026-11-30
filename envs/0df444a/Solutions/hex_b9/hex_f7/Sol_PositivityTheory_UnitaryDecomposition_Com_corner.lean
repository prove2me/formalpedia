-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.corner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:11.757844+00:00
-- url     : https://prove2.me/submissions/97dc6765-481f-4989-a809-e490c18547a4

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_6c.hex_f0.Thm_Formalism_REAL_quantumMinorColSkew_holds
import Theorems.hex_16.hex_cd.Thm_Formalism_REAL_quantumMinorRowSkew_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V}
  {m : Fin (N + 1) → ℂ}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (hE : GlRel E) (z : Fin (N + 1)) (ι : Fin N → Fin (N + 1)) (hι : Function.Injective ι) (hz : ∀ a, ι a ≠ z)
    (u : ℂ) : qminor E z.succAbove z.succAbove u = qdet (fun a b => E (ι a) (ι b)) u := by
  choose f hf using fun a => Fin.exists_succAbove_eq (hz a)
  have hfi : Function.Injective f := fun a b h => hι (by rw [← hf a, ← hf b, h])
  let τ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have e : ι = z.succAbove ∘ τ := funext fun a => (hf a).symm
  have h1 : qdet (fun a b => E (ι a) (ι b)) u = qminor E ι ι u := by
    unfold qdet qminor Tm
    simp only [id, hι.eq_iff]
  rw [h1, e, quantumMinorRowSkew_holds, quantumMinorColSkew_holds _ _ _ _ hE, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp
end PositivityTheory.UnitaryDecomposition.Com
