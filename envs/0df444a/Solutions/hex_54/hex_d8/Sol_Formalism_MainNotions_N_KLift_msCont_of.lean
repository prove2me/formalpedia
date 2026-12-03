-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.msCont_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:46:14.823673+00:00
-- url     : https://prove2.me/submissions/254d58d7-4c9b-4864-aeb3-0ef582c7088a

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_3b.hex_7c.Thm_Formalism_MainNotions_N_Br_iota_cont
import Theorems.hex_b7.hex_cc.Thm_Formalism_MainNotions_N_rTwO_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution (hr : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r) {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) :
    MsCont i dc r hn := by
  intro x
  have hM := rTwO_cont D i r hr x
  refine continuous_matrix fun a b => ?_
  have h1 : Continuous fun g : Br.G D.nbr i _ hn =>
      rTwO D.nd i r x ((Br.iota D.nbr i _ hn g : Gw D.nd (K.plOf i dc n)) : GE D.nd) a b :=
    (hM.matrix_elem a b).comp (continuous_subtype_val.comp (Br.iota_cont D.nbr i _ hn))
  have h2 : Continuous fun y : D.nd.O i => (((D.nbr i _ hn).eO y : ↥(OL (D.nbr i _ hn).LL)) :
      ↥(D.nbr i _ hn).LL.1) := continuous_subtype_val.comp (D.nbr i _ hn).eO_cont
  have h3 : Continuous fun y : ↥(D.nbr i _ hn).LL.1 => (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn).inc y :=
    Continuous.subtype_mk continuous_subtype_val _
  exact h3.comp (h2.comp h1)
end Formalism.MainNotions.N.KLift
