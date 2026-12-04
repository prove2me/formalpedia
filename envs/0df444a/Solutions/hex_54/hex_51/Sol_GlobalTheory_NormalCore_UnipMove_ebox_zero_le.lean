-- Prove2me | solution 1 for GlobalTheory.NormalCore.UnipMove.ebox_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:31:44.84962+00:00
-- url     : https://prove2.me/submissions/aa4d623d-9388-4087-b460-f04f8e530a70

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
import Theorems.hex_f5.hex_c6.Thm_GlobalTheory_NormalCore_UnipMove_val_le_of_le
import Theorems.hex_a8.hex_aa.Thm_GlobalTheory_NormalCore_UnipMove_mem_ebox_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore.UnipMove
theorem _root_.solution {m l : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ) {N : ℕ} {r : Fin m → Fin l → ℕ}
    (hr : ∀ i j, N ≤ r i j ∧ r i j ≤ N + 1) {X : Matrix (Fin m) (Fin l) k} (hX : X ∈ ebox ϖ 0 r) (i : Fin m)
    (j : Fin l) : valuation k (X i j) ≤ valuation k ((ϖ ^ N : kˣ) : k) :=
  (mem_ebox_zero.1 hX i j).trans (val_le_of_le hϖ (hr i j).1)
end GlobalTheory.NormalCore.UnipMove
