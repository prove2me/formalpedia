-- Prove2me | solution 1 for Formalism.MainNotions.G.PolBridge.hwv_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:34:27.541808+00:00
-- url     : https://prove2.me/submissions/85d12e41-361f-4354-867e-b33c7e4b5b3b

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Theorems.hex_fa.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_complete_reducibility_of_semisimple
import Theorems.hex_34.hex_f8.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_weight_dominant_holds
import Theorems.hex_f5.hex_b5.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_locally_finite
import Theorems.hex_e5.hex_b7.Thm_Formalism_MainNotions_G_GLWeightTheory_subrep_restriction_of_reducibility
import Theorems.hex_79.hex_7b.Thm_Formalism_MainNotions_G_Joints_isGLRep_glOps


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.G.PolBridge
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (Lt : Letters (Fin N)) (S : Set (Fin N))
    (mu : Fin r → ℤ) (v : MvPolynomial (Fin N × Fin r) K) (hv : IsHWV (glOps K r Lt S) mu v) : Dominant mu := by
  obtain ⟨T, hTfin, hvT, hTst⟩ := polynomial_locally_finite K (Fin N) Lt r S v
  have hst : ∀ a b, ∀ x ∈ T, glOps K r Lt S a b x ∈ T := hTst
  have hres := subrep_restriction_of_reducibility (complete_reducibility_of_semisimple D h2) K _ r (glOps K r Lt S)
    (Formalism.MainNotions.G.Joints.isGLRep_glOps K (Fin N) Lt r S) T hst
  have : FiniteDimensional K T := hTfin
  refine highest_weight_dominant_holds K T r (restrictStableOperators _ T hst) hres.1 mu ⟨v, hvT⟩ ⟨?_, ?_, ?_⟩
  · intro h; exact hv.1 (congrArg Subtype.val h)
  · exact (hres.2.1 mu ⟨v, hvT⟩).2 hv.2.1
  · intro a b hab; exact Subtype.ext (hv.2.2 a b hab)
end Formalism.MainNotions.G.PolBridge
