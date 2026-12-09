-- Prove2me | solution 1 for Formalism.L2.Col.per_onto_dat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:54.990723+00:00
-- url     : https://prove2.me/submissions/ce5d0378-351e-4ccd-846f-1fd20b396bcc

import Definitions.hex_e5.hex_d2.Def_Formalism_LocalToGlobal_Columns_WordFin
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Definitions.hex_9c.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedPerDat
import Theorems.hex_46.hex_c5.Thm_Formalism_L2_Col_per_jMC_mem_Fi
import Theorems.hex_38.hex_19.Thm_Formalism_L2_Col_per_jMC_onto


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
namespace Formalism.L2.Col
theorem _root_.solution (d : ColDat) (a : ColArgs d) :
    (∀ z ∈ (ptEv (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx).Fi, ∃ F, jMCL (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx a.rowOk F = z) ∧
      ∀ F, jMCL (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx a.rowOk F ∈ (ptEv (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx).Fi :=
  ⟨fun z hz => per_jMC_onto (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx a.rowOk d.hX z hz,
    fun F => per_jMC_mem_Fi (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx a.rowOk d.hX F⟩
end Formalism.L2.Col
