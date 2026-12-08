-- Prove2me | solution 3 for Formalism.MainNotions.G.ColumnFamilies.projector_product_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:54:45.036063+00:00
-- url     : https://prove2.me/submissions/86080687-6047-436b-adfb-9fcffb277a9e

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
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
theorem solution (lam : ∀ i, Λ i) (i : κ) (l : List κ) (x : V) :
    projectorProduct J lam (i :: l) x = J.e i (lam i) (projectorProduct J lam l x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold J.e; try unfold lam; try unfold projectorProduct; first | rfl | ring | abel | norm_num | simp_all | grind)
