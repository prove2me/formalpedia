-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.mG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:37:32.351245+00:00
-- url     : https://prove2.me/submissions/d96e2008-667b-4e9f-809a-18c840ff0bc6

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_a7.hex_12.Thm_GlobalTheory_HatNF_Den_mDr
import Theorems.hex_ab.hex_03.Thm_GlobalTheory_HatNF_Den_mDrb
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution : L.G ∈ fm L := by
  show L.Dr * L.Drb * L.GG ∈ fm L
  exact mul_mem (mul_mem (mDr L) (mDrb L)) (of_fns L (m_GG L))
end GlobalTheory.HatNF.Den
