-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.inWjRg_zero_of_inA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:28.588553+00:00
-- url     : https://prove2.me/submissions/d7bfe308-6ff5-4065-9cd6-516916b7b36a

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_2d.hex_0f.Thm_Formalism_MainNotions_LemmaBAlt_lift_substitution_coeff_divisible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (w : O) {f : RHH O X} (hf : InA f)
    (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) (hg : IsGLW g) :
    InWjRg X.p X.n' O w 1 (hhLetters X.TT) g f 0 := by
  intro m
  obtain ⟨a, ha⟩ := lift_substitution_coeff_divisible X.p X.n' O w (hhLetters X.TT) 1 g hg f hf m
  exact ⟨w ^ degUS (hhLetters X.TT) 1 m * a, by rw [ha, pow_zero, one_mul]⟩
end Formalism.MainNotions.ColumnSystems.Pf
