-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OnlyStab.thetaA_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:09.306139+00:00
-- url     : https://prove2.me/submissions/e364528e-c126-41b4-a17b-d9ac74b5f3cd

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_CompanionTheory_OnlyStab_conjAd_invol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OnlyStab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.OnlyStab
theorem _root_.solution (x : GA E n) : thetaA E n (thetaA E n x) = x := by
  refine Units.ext ?_
  ext i j
  change conjAd E (conjAd E (x.val i j)) = x.val i j
  exact conjAd_invol _
end GlobalTheory.CompanionTheory.OnlyStab
