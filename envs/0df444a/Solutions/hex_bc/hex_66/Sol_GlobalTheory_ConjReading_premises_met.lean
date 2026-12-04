-- Prove2me | solution 1 for GlobalTheory.ConjReading.premises_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:25:28.30742+00:00
-- url     : https://prove2.me/submissions/53176348-4001-419c-9b4f-d3727f9b845f

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Theorems.hex_b1.hex_95.Thm_GlobalTheory_ConjReading_not_good_conj
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_70.hex_67.Thm_Formalism_IndefR_FWT_good_resC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjReading
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open scoped InnerProductSpace
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
namespace GlobalTheory.ConjReading
theorem _root_.solution (hl : LawsJ T) (i : Fin D.R.m) : ∃ σ : D.what₂.LL →+* ℂ, ¬ GoodEmb T.Q.c (res T σ) ∧
    T.V ((i : ℕ) + 1) (resC T σ) = Wc D i := by
  have key : ∃ σ : D.what₂.LL →+* ℂ, ¬ GoodEmb T.Q.c (res T σ) := by
    by_cases h : GoodEmb T.Q.c (res T D.what₂.embLL)
    · exact ⟨_, not_good_conj T h⟩
    · exact ⟨_, h⟩
  obtain ⟨σ, hσ⟩ := key
  exact ⟨σ, hσ, hl.spaceW _ (inR i) _ (good_resC T hσ)⟩
end GlobalTheory.ConjReading
