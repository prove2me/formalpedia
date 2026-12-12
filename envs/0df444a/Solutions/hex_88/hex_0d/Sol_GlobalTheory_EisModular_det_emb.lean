-- Prove2me | solution 1 for GlobalTheory.EisModular.det_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:42:20.005921+00:00
-- url     : https://prove2.me/submissions/d2a52de2-d989-44af-9493-714496d7aed9

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open NumberField Complex GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.RealMult GlobalTheory.LatJet
open GlobalTheory GlobalTheory.EisModular
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.EisModular
theorem _root_.solution {a b c d : F} (h : a * d - b * c = 1) (τ : Emb F) : τ a * τ d - τ b * τ c = 1 := by
  rw [← map_mul, ← map_mul, ← map_sub, h, map_one]
end GlobalTheory.EisModular
