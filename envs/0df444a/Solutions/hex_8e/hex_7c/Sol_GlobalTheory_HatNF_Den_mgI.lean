-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.mgI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:56:19.902144+00:00
-- url     : https://prove2.me/submissions/02fb8a65-027e-4ebd-add0-34ca2678537a

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_13.hex_22.Thm_GlobalTheory_HatNF_Den_mDri
import Theorems.hex_dd.hex_0b.Thm_GlobalTheory_HatNF_Den_mDrbi
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi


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
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution : TL.gI L ∈ fm L := by
  show L.Dri * L.Drbi * L.GGi ∈ fm L
  exact mul_mem (mul_mem (mDri L) (mDrbi L)) (of_fns L (m_GGi L))
end GlobalTheory.HatNF.Den
