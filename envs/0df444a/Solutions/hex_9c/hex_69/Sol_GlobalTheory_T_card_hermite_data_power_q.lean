-- Prove2me | solution 1 for GlobalTheory.T.card_hermite_data_power_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:30:26.356045+00:00
-- url     : https://prove2.me/submissions/541c200e-bd2e-4dd9-9326-d77f70ee345d

import Mathlib
import Definitions.hex_32.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardHermiteDataPowerQ
import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardHermiteDataPowerQStatement
import Theorems.hex_1a.hex_4a.Thm_GlobalTheory_HermCount_card_hData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic GLnLocal Iwasawa
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (l : Fin n → ℕ), Nat.card (GlobalTheory.HermCount.HData F n l) = Spherical.qF F ^ (∑ i : Fin n, (n - 1 - i.val) * l i) := by
  first | exact @GlobalTheory.HermCount.card_hData | exact GlobalTheory.HermCount.card_hData | (intros; apply GlobalTheory.HermCount.card_hData <;> assumption)
end _root_.GlobalTheory.T
