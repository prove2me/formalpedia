-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.blkAt_glEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:25.382162+00:00
-- url     : https://prove2.me/submissions/83f9252e-7f43-409a-8b14-6ca68bc44743

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Theorems.hex_5f.hex_e1.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_glEmb__2c09d9a2c7c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Glue
namespace PositivityTheory.RgUd.Form.ColumnElementGluing
theorem _root_.solution {m N : ℕ} (h : m + 2 ≤ N) (g : GL (Fin (m + 1)) k) :
    blkAt k (m + 2) N h (glEmb k (m + 1) g) = blkAt k (m + 1) N (by omega) g := by
  exact Glue.blkAt_glEmb' h g
end PositivityTheory.RgUd.Form.ColumnElementGluing
