-- Prove2me | solution 1 for GlobalTheory.TopInv.PhiTop_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:31.662659+00:00
-- url     : https://prove2.me/submissions/2f4a83d4-76db-47c4-95d0-3a0ff907d7f3

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_ed.hex_12.Thm_GlobalTheory_TopInv_PhiGS_add
import Theorems.hex_fe.hex_59.Thm_GlobalTheory_TopInv_PhiG_add
import Theorems.hex_8a.hex_a0.Thm_GlobalTheory_TopInv_PhiQ_add
import Theorems.hex_bd.hex_03.Thm_GlobalTheory_TopInv_qOf_mem
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_TopInv_qOf_ne
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
theorem solution {R : Ranks} (Ch : Chars X Pr R.m) (sharp : Bool) (m2 : ℕ) (hm : R.m = m2 + 2) (P : HeightOneSpectrum (𝓞 X.E))
    (x z : HomE X.E (R.N (m2 + 1) + cOf R (m2 + 1)) ((R.N R.m - 1) + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / (qOf P : X.E))) :
    PhiTop Ch mu sharp m2 P (x + z) = PhiTop Ch mu sharp m2 P x := by
  have hc : cOf R (m2 + 1) = 0 := by unfold cOf; omega
  unfold PhiTop
  split_ifs
  · exact PhiGS_add (qOf_mem P) (qOf_ne P) _ _ _ _ _ _ _ _ _ _ hc x z hz
  · exact PhiG_add (qOf_mem P) (qOf_ne P) _ _ _ _ _ _ _ _ _ _ hc x z hz
  · exact PhiQ_add (qOf_mem P) (qOf_ne P) _ _ _ _ _ _ hc x z hz
