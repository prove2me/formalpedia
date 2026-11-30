-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.co_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:55:17.949168+00:00
-- url     : https://prove2.me/submissions/38971318-477d-491c-8ce4-54c8354a2df1

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Theorems.hex_b0.hex_b8.Thm_PositivityTheory_HtPt_Sgp_co_apply
import Theorems.hex_a9.hex_41.Thm_PositivityTheory_HtPt_Sgp_cz_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution (p : ℕ) : Function.Surjective (co (E := E) (n := n) p) := by
  intro y
  obtain ⟨x, hx⟩ := cz_surj (E := E) (n := n) (fun m => ((y m).cast : ℤ))
  refine ⟨x, ?_⟩
  funext m
  rw [co_apply, hx]
  exact ZMod.intCast_zmod_cast (y m)
end PositivityTheory.HtPt.Sgp
