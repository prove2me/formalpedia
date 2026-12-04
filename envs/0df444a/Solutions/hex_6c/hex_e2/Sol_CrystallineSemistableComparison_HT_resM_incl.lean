-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.resM_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:10.425733+00:00
-- url     : https://prove2.me/submissions/d1cb78a6-4826-48a7-a9fc-35f4593c53ca

import Mathlib
import Definitions.hex_00.hex_a7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsDlogFirstChernClass
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
variable {Q}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) (r r' : ℤ) (n : ℕ) (x : CH.H (sq (thFil L r) (thFil L r')) n) :
    (resM Q' r r').pull n x = ((incl h).sq (incl_fil h r) (incl_fil h r')).pull n ((resM Q r r').pull n x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => ?_))
  change (z.1 (s ⋙ Q'.ι) : sqM _ _ _) = ((incl h).sq (incl_fil h r) (incl_fil h r')).τ _ (z.1 (s ⋙ Q'.ι))
  obtain ⟨y, hy, e⟩ := sq_surj _ _ (z.1 (s ⋙ Q'.ι))
  rw [← e]
  rfl
end CrystallineSemistableComparison.HT
