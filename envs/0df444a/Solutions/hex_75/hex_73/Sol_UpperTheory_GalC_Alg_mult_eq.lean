-- Prove2me | solution 1 for UpperTheory.GalC.Alg.mult_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:55:43.031702+00:00
-- url     : https://prove2.me/submissions/fe56e161-526e-4b31-ba03-08919b9eb297

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_c6.hex_c2.Thm_UpperTheory_GalC_Alg_qK_inj
import Theorems.hex_19.hex_c2.Thm_UpperTheory_GalC_Alg_map_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution (x : S) : heckeMult (cutT T S) (cutAct T act S) x = heckeMult T act x.1 := by
  unfold heckeMult
  rw [← map_eig T act S hs x, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ?_
  rw [injective_iff_map_eq_zero]
  exact fun v hv => Subtype.ext (qK_inj T act S hs v.2 hv)
end UpperTheory.GalC.Alg
