-- Prove2me | solution 1 for GeneralPieces.pick_rows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:56:38.215853+00:00
-- url     : https://prove2.me/submissions/46543d1a-4813-4e14-9905-7293b343a01f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_66.hex_a0.Def_GeneralPieces_Tied_Defs
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_f8.hex_32.Def_GeneralPieces_Rec_Chain
import Definitions.hex_e2.hex_0b.Def_GeneralPieces_Rec_Descend
import Definitions.hex_a6.hex_61.Def_GeneralPieces_Rec_Level
import Definitions.hex_cf.hex_e2.Def_ClauseBound_Gen_Pick
import Definitions.hex_ac.hex_2d.Def_ClauseBound_Gen_Seq
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_b4.hex_44.Def_ClauseBound_Alg_Enum
import Definitions.hex_91.hex_61.Def_ClauseBound_Alg_Grid
import Definitions.hex_bb.hex_df.Def_ClauseBound_Alg_CertEnum
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
import Definitions.hex_6c.hex_c5.Def_ClauseBound_Alg_CertLevel
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Theorems.hex_cf.hex_9f.Thm_GeneralPieces_K_strictMono
import Theorems.hex_bc.hex_37.Thm_GeneralPieces_pick_spec
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen Levels.Gen
namespace GeneralPieces
theorem _root_.solution (P : PiecesF) (x₀ : ℕ) (hx : 18 ≤ x₀) (l lam B : ℕ) (I : PInst) (hI : WFe (K x₀ l) lam B I) :
    (Pick.pick P x₀ (List.replicate I.2.length ())).2 = idx P x₀ l := by
  obtain ⟨-, hp2, hp3, hp4⟩ := pick_spec P x₀
  have hmono := K_strictMono x₀ hx
  obtain ⟨b, hb⟩ : ∃ b : U, b = List.replicate I.2.length () := ⟨_, rfl⟩
  have hbl : b.length = K x₀ l := by rw [hb, List.length_replicate, hI.1.rows]
  have h3 := hp3 b (by rw [hbl]; exact hmono.monotone (Nat.zero_le l))
  have h4 := hp4 b
  rw [hbl] at h3 h4
  have hl : (Pick.pick P x₀ b).1.length = l := by
    have a1 := hmono.le_iff_le.1 h3
    have a2 := hmono.lt_iff_lt.1 h4
    omega
  rw [← hb, hp2, hl]
end GeneralPieces
