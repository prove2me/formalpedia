-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.val_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:37.129754+00:00
-- url     : https://prove2.me/submissions/058174f4-773d-4ed1-b433-6bccf4e270f5

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf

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
theorem _root_.solution (p : ℕ) [NeZero p] (z : ℤ) :
    ((((z : ZMod p).val : ℕ) : R)) - (z : R) ∈ Ideal.span {(p : R)} := by
  rw [Ideal.mem_span_singleton]
  have h := ZMod.val_intCast (n := p) z
  have h2 : (((z : ZMod p).val : ℕ) : R) - (z : R) = ((-((p : ℤ) * (z / p)) : ℤ) : R) := by
    have h3 : (((z : ZMod p).val : ℕ) : R) = ((((z : ZMod p).val : ℕ) : ℤ) : R) := by push_cast; rfl
    rw [h3, h, Int.emod_def]
    push_cast
    ring
  rw [h2]
  push_cast
  exact ⟨-((z / p : ℤ) : R), by ring⟩
end PositivityTheory.HtPt.Sgp
