-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.crossM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:38:41.250584+00:00
-- url     : https://prove2.me/submissions/8e7fb849-08c5-4bde-af46-678a1912489e

import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W}
variable {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F a a'}
  {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (m : IsMatched B G X om om' R Rf) : Cross B G.M om G.M' om' R.p Rf.p R.p' Rf.p' :=
  ⟨m.fin.equiv, m.real.lie, m.real.cpt⟩
end PositivityTheory.ThKG.Loc
