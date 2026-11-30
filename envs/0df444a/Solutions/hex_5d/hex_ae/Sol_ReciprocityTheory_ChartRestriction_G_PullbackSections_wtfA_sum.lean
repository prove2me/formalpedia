-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:06:30.401432+00:00
-- url     : https://prove2.me/submissions/a2b3a596-5b89-44d6-95ac-27f23235ab2e

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_c8.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_zero
import Theorems.hex_69.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hA : TanAddSt Xo) {V : tEps x ⟶ Xo.univ.t.G} (h : IsTanAt x V.left) {Jt : Type}
    (s : Finset Jt) (c : Jt → S) : ∏ i ∈ s, (wtfA_sO x (c i) ≫ V) = wtfA_sO x (∑ i ∈ s, c i) ≫ V := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, wtfA_zero x h]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, wtfA_add x hA h]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
