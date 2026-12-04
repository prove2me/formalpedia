-- Prove2me | solution 1 for GlobalTheory.LastSteps.good_PhiTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:57:45.832924+00:00
-- url     : https://prove2.me/submissions/cfa68fd1-1eef-4b88-b061-7f40dd3d5b06

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainDataGuarded
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Theorems.hex_59.hex_91.Thm_GlobalTheory_LastSteps_good_PhiG
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_LastSteps_good_PhiGS
import Theorems.hex_c1.hex_b7.Thm_GlobalTheory_LastSteps_lamY_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace GlobalTheory.LastSteps
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) (sharp : Bool) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vGs) :
    Good P (homS (LocE.lamY P (qOf P) (R.N (m2 + 1)) (cOf R (m2 + 1)) fun i => i + 1) (stdAt X.E (R.N R.m - 1) P))
      (PhiTop Ch mu sharp m2 P) := by
  have h1 : R.k ≤ R.N (m2 + 1) := Nat.le_add_right _ _
  have h3 : R.r + (R.m - 1) * R.t = R.N (m2 + 1) + cOf R (m2 + 1) := by
    unfold Ranks.r Ranks.N cOf
    rw [hm, show m2 + 2 - 1 = m2 + 1 from rfl, mul_add (m2 + 1)]
    omega
  have h4 : R.N (m2 + 1) + cOf R (m2 + 1) ≤ R.N R.m - 1 + 0 := by
    unfold Ranks.N cOf
    rw [hm, show m2 + 2 = m2 + 1 + 1 from rfl, add_mul (m2 + 1)]
    omega
  rw [← lamY_zero fun i => i + 1]
  unfold PhiTop
  rw [if_pos hP]
  split_ifs
  · exact good_PhiGS _ _ h1 (by omega) h3 h4
  · exact good_PhiG _ _ h1 (by omega) h3 h4
end GlobalTheory.LastSteps
