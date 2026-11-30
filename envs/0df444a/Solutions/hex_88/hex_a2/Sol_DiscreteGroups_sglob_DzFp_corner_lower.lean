-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.corner_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:33:28.74332+00:00
-- url     : https://prove2.me/submissions/3741444b-2222-4afb-af42-121ec382f9d6

import Mathlib
import Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
import Definitions.hex_ef.hex_5b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpVec
import Definitions.hex_56.hex_ae.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSum
import Theorems.hex_14.hex_a1.Thm_DiscreteGroups_sglob_DzFp_mem_lowB
import Theorems.hex_27.hex_9b.Thm_DiscreteGroups_sglob_DzRed_corner_cs_cs
import Theorems.hex_5e.hex_e1.Thm_DiscreteGroups_sglob_DzRed_corner_cs_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {m : ℕ} {b : GL (Fin m) k} (hb : b ∈ lowB k m) :
    ∀ r c : Fin (m + 1), r < c → (corner b : Matrix (Fin (m + 1)) (Fin (m + 1)) k) r c = 0 := by
  intro r c hrc
  induction r using Fin.lastCases with
  | last => exact absurd hrc (not_lt.2 (Fin.le_last _))
  | cast r =>
    induction c using Fin.lastCases with
    | last => exact corner_cs_last b r
    | cast c => rw [corner_cs_cs]; exact mem_lowB.1 hb r c (Fin.castSucc_lt_castSucc_iff.1 hrc)
end DiscreteGroups.sglob.DzFp
