-- Prove2me | solution 1 for ThreeSatPrinted.algPseudocode_decides_viaC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:37:08.539847+00:00
-- url     : https://prove2.me/submissions/ec8b2b5f-ff4a-4cfd-b27b-fef2912f6ea4

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ed.hex_7e.Def_ThreeSatPrinted_Defs
import Definitions.hex_36.hex_b2.Def_Eight_SecProof_Proof
import Definitions.hex_d6.hex_78.Def_Eight_Level_SecPseudocode
import Definitions.hex_eb.hex_83.Def_ThmEveryDeltaStatement
import Definitions.hex_ce.hex_ba.Def_ThreeSatOnTree_ThmEveryDelta
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Definitions.hex_80.hex_e6.Def_WidthK_Poly_Decode
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Mathlib.Tactic.Positivity
import Definitions.hex_08.hex_22.Def_ThreeSatPrinted_ThmEveryDelta
import Theorems.hex_ab.hex_c5.Thm_ThreeSatPrinted_SATCp_polyTimeSteps
import Theorems.hex_47.hex_ba.Thm_ThreeSatPrinted_algPseudocode_viaC

set_option autoImplicit false
section
section
open ThreeSatPrinted
open Groundwork Groundwork.Prog Groundwork.Prog.SatTopK WidthK.Prog UniformInK Paper Eight ThreeSatOnTree
namespace ThreeSatPrinted
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) : ∃ ℓ τ : ℕ, 24 ≤ τ ∧ PolyTimeSteps (SATCp ℓ τ) ∧ Paper.DecidesInSteps (SATCp ℓ τ) δ := by
  obtain ⟨τ, δ', hδ', hτ, -, h⟩ := algPseudocode_viaC hδ
  exact ⟨Level.firstLevel hδ', τ, hτ, SATCp_polyTimeSteps _ τ, h⟩
end ThreeSatPrinted
