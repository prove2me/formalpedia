-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.jointType_le_biPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:26:07.45013+00:00
-- url     : https://prove2.me/submissions/b233a6c1-f054-42b8-abc6-fd7604827583

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_7a.hex_ee.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_letter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (Fd : Type) [Field Fd] [CharZero Fd] {N r K : ℕ} (LL : Letters (Fin N))
    (b' b'' : Fin N → ℕ) (P1 : PPath r N LL b') (P2 : PPath K N LL b'') :
    jointType Fd LL P1.mu P2.mu ≤ biPol Fd b' b'' := by
  intro x hx
  unfold biPol
  rw [mem_restrictSupport_iff]
  intro mm hmm i
  have hx' := fun i => Submodule.mem_inf.mp ((Submodule.mem_iInf _).mp hx i)
  exact ⟨jone_letter LL _ (Fin.castAdd_injective _ _) b' P1 x (fun i => (hx' i).1) mm (Finset.mem_coe.mp hmm) i,
    jone_letter LL _ (Fin.natAdd_injective _ _) b'' P2 x (fun i => (hx' i).2) mm (Finset.mem_coe.mp hmm) i⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
