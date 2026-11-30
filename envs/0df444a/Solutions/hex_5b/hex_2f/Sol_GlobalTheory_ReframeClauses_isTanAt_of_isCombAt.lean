-- Prove2me | solution 1 for GlobalTheory.ReframeClauses.isTanAt_of_isCombAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:17:52.962+00:00
-- url     : https://prove2.me/submissions/92fe781b-3c72-46b8-9421-12172c51dc0b

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Theorems.hex_1f.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_comb_tan
import Theorems.hex_54.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_isComb_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.ReframeClauses
theorem _root_.solution {x : Sp S ⟶ Xo.X} {m : ℕ} {v : Fin m → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)}
    (hv : ∀ j, IsTanAt x (v j)) {a : Fin m → S} {w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left}
    (h : IsCombAt x v a w) : IsTanAt x w := by
  rw [← (ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_isComb_iff x v hv a w).1 h]
  exact ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_comb_tan x _ (fun j => hv j) a
end GlobalTheory.ReframeClauses
