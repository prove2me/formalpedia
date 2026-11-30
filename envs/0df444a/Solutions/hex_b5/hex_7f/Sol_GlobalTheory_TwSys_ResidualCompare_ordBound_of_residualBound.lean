-- Prove2me | solution 1 for GlobalTheory.TwSys.ResidualCompare.ordBound_of_residualBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:32:20.038264+00:00
-- url     : https://prove2.me/submissions/f409c332-35e5-48b2-b886-3ba49c6141d9

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_bc.hex_38.Thm_GlobalTheory_TwSys_ResidualCompare_ordBound_zero_iff
import Theorems.hex_74.hex_fc.Thm_GlobalTheory_TwSys_ResidualCompare_loose_of_residualBoundOn
import Theorems.hex_6c.hex_e3.Thm_P2M_GlobalTheory_TwSys_ResidualCompare_AtLevel__mono_a6b734707760
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)
namespace GlobalTheory.TwSys.ResidualCompare
theorem _root_.solution (i : X.Tw) (hl : nu X i = 0) (hg : ∀ s, goodS bkP i s ↔ GalHyp bkP i s)
    (h : ResidualBound bkP i) : OrdBound bkP i 0 := by
  refine (ordBound_zero_iff bkP i).2 fun T hT => ?_
  obtain ⟨R, n, M₀, hM⟩ := loose_of_residualBoundOn bkP h hl fun s hs => (hg s).1 hs
  exact ⟨R, n, M₀, fun M hle => (hM M hle).mono bkP fun s hs => (hg s).2 (hT s hs)⟩
end GlobalTheory.TwSys.ResidualCompare
