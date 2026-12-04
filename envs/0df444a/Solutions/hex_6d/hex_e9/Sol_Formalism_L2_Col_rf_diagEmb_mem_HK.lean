-- Prove2me | solution 1 for Formalism.L2.Col.rf_diagEmb_mem_HK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:52.231896+00:00
-- url     : https://prove2.me/submissions/de02d496-bb4f-465f-85d2-9db7c2db6980

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_Columns_RowFormsSum
import Theorems.hex_88.hex_87.Thm_Formalism_L2_Col_HK_eq_HPar
import Theorems.hex_3d.hex_19.Thm_Formalism_L2_Col_firstBlock_diagEmb_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [CommRing κ] {n r : ℕ} (h : r ≤ n) (bl : List ℕ) (g : GL (Fin r) κ)
    (hg : diagEmb κ h g ∈ HK n κ r bl) : g = 1 := by
  rw [HK_eq_HPar h bl, mem_HPar] at hg
  obtain ⟨hB, h0⟩ := hg
  have := Subgroup.mem_bot.mp h0
  rwa [firstBlock_diagEmb_eq] at this
end Formalism.L2.Col
