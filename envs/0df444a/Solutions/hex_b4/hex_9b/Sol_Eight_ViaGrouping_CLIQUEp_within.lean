-- Prove2me | solution 1 for Eight.ViaGrouping.CLIQUEp_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:25:04.167255+00:00
-- url     : https://prove2.me/submissions/d291f61e-5f35-41bf-8298-be9eb4dcf448

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2e.hex_3e.Def_Eight_ViaGrouping_AlgDefs
import Definitions.hex_22.hex_19.Def_Eight_ViaGrouping_LemGrouping
import Definitions.hex_d8.hex_64.Def_Eight_ViaGrouping_LevelEnd
import Definitions.hex_d2.hex_23.Def_Eight_ViaGrouping_GridPsi
import Definitions.hex_1b.hex_54.Def_Eight_ViaGrouping_Count
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
import Theorems.hex_e9.hex_17.Thm_Eight_ViaGrouping_two_le_levelK
import Theorems.hex_89.hex_56.Thm_Eight_Level_levelE_nonneg
import Theorems.hex_9f.hex_de.Thm_Eight_ViaGrouping_levelAlgP_gridPsi_correct
import Theorems.hex_2a.hex_c0.Thm_Eight_ViaGrouping_stGridPsi
import Theorems.hex_02.hex_a2.Thm_Eight_ViaGrouping_stLemGrouping
import Theorems.hex_72.hex_4b.Thm_Groundwork_Prog_bruteE_correct
import Theorems.hex_a8.hex_c3.Thm_Paper_levelK_succ


set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Groundwork Groundwork.Prog Paper Eight.SecNetworks Eight.Level
namespace Eight.ViaGrouping
theorem _root_.solution (ℓ : ℕ) : (CLIQUEp ℓ).Within (levelK ℓ) (Level.levelE ℓ) := by
  induction ℓ with
  | zero => exact bruteE_correct _
  | succ ℓ ih =>
    have hK : 2 ≤ levelK ℓ := two_le_levelK ℓ
    have hg : levelK ℓ ≤ levelG ℓ := by
      have : levelK ℓ ≤ levelK ℓ ^ 8 := Nat.le_self_pow (by norm_num) _
      unfold levelG
      omega
    have h := levelAlgP_gridPsi_correct stGridPsi hK hg (Level.levelE_nonneg ℓ) (stLemGrouping (levelK ℓ) (Level.levelE ℓ) (CLIQUEp ℓ) hK (Level.levelE_nonneg ℓ) ih)
    rw [levelK_succ]
    exact h
end Eight.ViaGrouping
