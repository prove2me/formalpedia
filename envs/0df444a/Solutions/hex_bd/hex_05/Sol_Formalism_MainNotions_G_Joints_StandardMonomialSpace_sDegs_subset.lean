-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:43:09.167069+00:00
-- url     : https://prove2.me/submissions/133538a8-289b-4d9f-82fa-8c81aeb42f76

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n) (G : MvPolynomial (ι × Fin n) R)
    (s : Set ℤ) (h : ∀ m, SuppIn s ((twistSub LL S j G).coeff m)) : ∀ k ∈ sDegs LL S j G, k ∈ s := by
  intro k hk
  unfold sDegs at hk
  rw [Finset.mem_biUnion] at hk
  obtain ⟨m, -, hm⟩ := hk
  exact h m k (Finsupp.mem_support_iff.mp hm)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
