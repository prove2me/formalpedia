-- Prove2me | solution 1 for Formalism.L2.Col.HasBlocks.heckePoly_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:41.818569+00:00
-- url     : https://prove2.me/submissions/70c5bb9b-cab5-4e48-a34c-caa9628d6ed3

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_e4.hex_6f.Thm_Formalism_L2_Col_blockPoly_eval_inv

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
open Polynomial
variable {L : Type} [Field L]
variable {Pl : Type}
namespace Formalism.L2.Col
namespace HasBlocks
theorem _root_.solution {n : ℕ} {q : Pl → ℕ} {t : ℕ} {bl : List (Pl → L)} {x : Pl × ℕ → L}
    (hb : BlockOk t bl) (h : HasBlocks n q t bl x) (P : Pl) : heckePoly n q x P ≠ 1 := by
  intro h1
  obtain ⟨ν, bl', rfl⟩ := List.exists_cons_of_ne_nil hb.ne_nil
  have hd := h P
  rw [h1, List.map_cons, List.prod_cons] at hd
  have h2 := Polynomial.eval_dvd (x := (ν P)⁻¹) ((Dvd.intro _ rfl).trans hd)
  rw [blockPoly_eval_inv (hb.ne_zero ν (List.mem_cons_self) P) (q P) hb.one_le, eval_one, zero_dvd_iff] at h2
  exact one_ne_zero h2
end HasBlocks
end Formalism.L2.Col
