-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.component_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:18:32.132562+00:00
-- url     : https://prove2.me/submissions/53c4adf0-7700-40e9-8738-e38004206aa9

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_7a.hex_dd.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_component_iff_fixed
import Theorems.hex_78.hex_fd.Thm_Formalism_MainNotions_G_ColumnFamilies_projectors_commute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (i : κ) (a : Λ i) (j : κ) (c : Λ j) (x : V) (hx : x ∈ J.W i a) : J.e j c x ∈ J.W i a := by
  rw [mem_component_iff_fixed (J.sys i)] at hx ⊢
  rw [projectors_commute, hx]
end Formalism.MainNotions.G.ColumnFamilies
