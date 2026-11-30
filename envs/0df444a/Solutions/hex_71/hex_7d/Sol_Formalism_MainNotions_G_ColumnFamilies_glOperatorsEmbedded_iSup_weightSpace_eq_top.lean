-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_iSup_weightSpace_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:42.077307+00:00
-- url     : https://prove2.me/submissions/bd8df00c-2fd0-4c08-86dc-e017b41f8e1a

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_88.hex_d0.Thm_Formalism_MainNotions_G_ColumnFamilies_monomial_mem_weightSpace_glOperators
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S T : Set (Fin N)) (e : Fin m → Fin k)
  (e' : Fin m' → Fin k)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : (⨆ mu : Fin m → ℤ, weightSp (glOpsE F LL S e) mu) = ⊤ := by
  rw [eq_top_iff]
  intro G _
  induction G using MvPolynomial.induction_on' with
  | monomial mm c => exact Submodule.mem_iSup_of_mem _ (monomial_mem_weightSpace_glOperators LL S e mm c)
  | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)
end Formalism.MainNotions.G.ColumnFamilies
