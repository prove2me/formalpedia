-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.qw_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:02:40.396189+00:00
-- url     : https://prove2.me/submissions/f0e05485-19a6-4e68-bd2f-bc34e924f555

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_da.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBF_qreal_pos
import Theorems.hex_91.hex_35.Thm_Formalism_FourierDecayAlt_P_PBF_qC_ofReal
import Theorems.hex_88.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBF_qw_factor
import Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_P_PBF_cutWord_pairwise
import Theorems.hex_c4.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBF_cutWord_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (hOK : P.OK) (l0 : ℕ) (hl1 : 1 ≤ l0) (hlk : l0 ≤ P.k) (w : List C.Letter) (ys : List ℝ)
    (h1 : KB.CutWord P l0 (KB.plusW ys w)) (_h2 : KB.CutWord P l0 (KB.minusW ys w)) :
    ∀ y ∈ ys, 0 < (qw (M.qC P) (D.positionted w) (y : ℂ)).re ∧ (qw (M.qC P) (D.positionted w) (y : ℂ)).im = 0 := by
  intro y hy
  have hmem : (true, y) ∈ KB.plusW ys w := by
    rw [plusW_eq]; exact List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩)
  have hcut := cutWord_mem P h1 hmem
  have hpw := cutWord_pairwise P h1
  rw [plusW_eq] at hpw
  have hsep := (List.pairwise_append.1 hpw).2.2
  obtain ⟨c, hc, hce⟩ := qw_factor (M.qC P) (D.positionted w) y (by
    intro l hl
    unfold D.positionted at hl
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hl
    exact ⟨(w.get a).2, rfl, hsep _ (List.mem_map.2 ⟨y, hy, rfl⟩) _ (List.get_mem _ _)⟩)
  rw [hce, qC_ofReal]
  have hq := qreal_pos P hOK l0 hl1 hlk y hcut
  constructor
  · rw [← Complex.ofReal_mul, Complex.ofReal_re]; exact mul_pos hc hq
  · rw [← Complex.ofReal_mul, Complex.ofReal_im]
end Formalism.FourierDecayAlt.P.PBF
