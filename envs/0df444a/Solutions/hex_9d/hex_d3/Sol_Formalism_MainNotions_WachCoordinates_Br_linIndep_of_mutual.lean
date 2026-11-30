-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.linIndep_of_mutual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:04:39.906239+00:00
-- url     : https://prove2.me/submissions/554b4512-8c2a-471b-9769-e28f8b47579a

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_00.hex_86.Thm_Bl_FirstBlockLemmaI_goal1
import Theorems.hex_92.hex_ac.Thm_Bl_general_b_fact_right_form_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
    {r : ℕ} (e w : Fin r → V) (he : LinearIndependent R e) {α β : R} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h1 : ∀ a, β • w a ∈ Submodule.span R (Set.range e))
    (h2 : ∀ l, α • e l ∈ Submodule.span R (Set.range w)) : LinearIndependent R w := by
  first | exact Bl.general_b_fact_right_form.goal1 .. | (apply Bl.general_b_fact_right_form.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_right_form.goal1 <;> assumption) | (apply @Bl.general_b_fact_right_form.goal1 <;> assumption) | (intros; apply @Bl.general_b_fact_right_form.goal1 <;> assumption) | (apply @Bl.general_b_fact_right_form.goal1 <;> first | assumption | infer_instance) | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w he α β hα hβ h1 h2 | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w he α β hα hβ h1 | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w he α β hα hβ | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w he α β hα | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w he α β | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w he α | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w he | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e w | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r e | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› r | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› ‹_› | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› ‹_› | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› ‹_› | exact @Bl.general_b_fact_right_form.goal1 R V ‹_› | exact @Bl.general_b_fact_right_form.goal1 R V | exact @Bl.general_b_fact_right_form.goal1 R
end Formalism.MainNotions.WachCoordinates.Br
