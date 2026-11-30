-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_srcHalf_of__de0e4ab3484a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:55.860661+00:00
-- url     : https://prove2.me/submissions/56a072c0-e26c-4c18-b049-119392eb95d9

import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
import Theorems.hex_11.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_symIntAt
import Theorems.hex_c6.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_monoAt
import Theorems.hex_a9.hex_7e.Thm_Formalism_MainNotions_ColumnSystems_Pf_srcHalf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc H : ℝ} (hCm : 13 ≤ Cm) (hCt : 30 ≤ Ct)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (h44 : Lemma44At C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hP : PlaneAt) :
    SrcHalfAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc :=
  srcHalf_of hCm hCt hstd h44 monoAt hP (symIntAt C0 CE1 CE2)
end Formalism.MainNotions.ColumnSystems.Pf
