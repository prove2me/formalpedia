-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.IsFac.of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:41:12.728475+00:00
-- url     : https://prove2.me/submissions/5845dfad-2bd2-4e69-9d12-dedec7a30c76

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_ColumnSystems_Pf_wj_mono
import Theorems.hex_76.hex_34.Thm_Formalism_MainNotions_ColumnSystems_Pf_wj_smul_pow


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
namespace IsFac
theorem _root_.solution {w : O} {f sg r : RHH O X} {o e : ℕ} (hA : InA f)
    (hord : ∀ g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n'), IsGLW g →
      InWjRg X.p X.n' O w 1 (hhLetters X.TT) g f o)
    (he : 1 ≤ e) (hs : InA sg) (hr : InA r)
    (hl : liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 f = (w ^ o) • (sg + (w ^ e) • r)) : IsFac w f o sg where
  inA := hA
  ord := hord
  sym := by
    rw [hl, smul_add, add_sub_cancel_left, smul_smul, ← pow_add]
    have := wj_smul_pow ((inA_iff_wj w).1 hr) (o + e)
    rw [zero_add] at this
    exact wj_mono (by omega) this
  sgInt := hs
end IsFac
end Formalism.MainNotions.ColumnSystems.Pf
