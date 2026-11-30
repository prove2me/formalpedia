-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.sum_co_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:50:41.303134+00:00
-- url     : https://prove2.me/submissions/b8968642-5197-4c3e-bf95-07a06abe2e9c

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Theorems.hex_59.hex_3e.Thm_PositivityTheory_HtPt_Sgp_val_sub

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
variable {R : Type} [CommRing R]
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution (p : ℕ) [NeZero p] (l : Ix E n → R) (x : Fin n → 𝓞 E) :
    ∑ m, l m * ((co p x m).val : R) - ∑ m, l m * (cz x m : R) ∈ Ideal.span {(p : R)} := by
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [← mul_sub]
  exact Ideal.mul_mem_left _ _ (val_sub p _)
end PositivityTheory.HtPt.Sgp
