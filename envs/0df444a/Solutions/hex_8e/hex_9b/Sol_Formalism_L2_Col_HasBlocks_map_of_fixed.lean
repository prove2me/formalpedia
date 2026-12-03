-- Prove2me | solution 1 for Formalism.L2.Col.HasBlocks.map_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:40:43.469423+00:00
-- url     : https://prove2.me/submissions/1c378fe2-2e19-4ce5-90f7-765e5318c09e

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_07.hex_17.Thm_Formalism_L2_Col_hasBlocks_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V Pl : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.L2.Col
namespace HasBlocks
theorem _root_.solution {L : Type} [Field L] (φ : L →+* L) {n : ℕ} {q : Pl → ℕ} {t : ℕ}
    {bl : List (Pl → L)} {x : Pl × ℕ → L} (hfix : ∀ ν ∈ bl, ∀ P, φ (ν P) = ν P)
    (h : HasBlocks n q t bl x) : HasBlocks n q t bl fun i => φ (x i) := by
  have e : (bl.map fun ν P => φ (ν P)) = bl := by
    conv_rhs => rw [← List.map_id bl]
    exact List.map_congr_left fun ν hν => funext fun P => hfix ν hν P
  have h2 := (hasBlocks_map φ n q t bl x).2 h
  rwa [e] at h2
end HasBlocks
end Formalism.L2.Col
