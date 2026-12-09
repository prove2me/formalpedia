-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.IsFac.congr_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:34.808088+00:00
-- url     : https://prove2.me/submissions/a5e98167-eba3-4eb0-83a6-b1f046fd7bea

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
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
theorem _root_.solution {w : O} {f sg sg' : RHH O X} {o : ℕ} (h : IsFac w f o sg) (h' : InWj w (sg - sg') 1)
    (hi : InA sg') : IsFac w f o sg' where
  inA := h.inA
  ord := h.ord
  sym := by
    have e : liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 f - (w ^ o) • sg' =
        (liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 f - (w ^ o) • sg) + (w ^ o) • (sg - sg') := by
      rw [smul_sub]; abel
    rw [e]
    have := wj_smul_pow h' o
    rw [add_comm 1 o] at this
    exact (wjSub w (o + 1)).add_mem h.sym this
  sgInt := hi
end IsFac
end Formalism.MainNotions.ColumnSystems.Pf
