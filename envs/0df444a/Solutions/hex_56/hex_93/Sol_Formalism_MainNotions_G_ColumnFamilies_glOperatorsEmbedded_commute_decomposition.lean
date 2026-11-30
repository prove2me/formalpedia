-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_commute_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:33:04.130022+00:00
-- url     : https://prove2.me/submissions/21d35a2f-c921-451b-91f4-3b3bf04ceba6

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_of_preserve
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm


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
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S S' : Set (Fin N))
    (e : Fin m → Fin k) (e' : Fin m' → Fin k)
    (pr : (Fin m → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F))
    (pr' : (Fin m' → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F))
    (sys : DecSys (isoSub (glOpsE F LL S e)) pr) (sys' : DecSys (isoSub (glOpsE F LL S' e')) pr')
    (hpres : ∀ c d mu, ∀ x ∈ isoSub (glOpsE F LL S e) mu, glOpsE F LL S' e' c d x ∈ isoSub (glOpsE F LL S e) mu)
    (a : Fin m → ℤ) (b : Fin m' → ℤ) : pr a * pr' b = pr' b * pr a := by
  have h1 : ∀ c d x, pr a (glOpsE F LL S' e' c d x) = glOpsE F LL S' e' c d (pr a x) :=
    fun c d x => (sys.comm_of_preserve (glOpsE F LL S' e' c d) (hpres c d) a x).symm
  have h3 := isoSub_map_of_comm (glOpsE F LL S' e') (pr a) h1
  exact LinearMap.ext fun x => sys'.comm_of_preserve (pr a) h3 b x
end Formalism.MainNotions.G.ColumnFamilies
