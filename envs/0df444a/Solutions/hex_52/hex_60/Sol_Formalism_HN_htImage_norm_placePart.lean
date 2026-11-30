-- Prove2me | solution 1 for Formalism.HN.htImage_norm_placePart
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T06:41:27.941564+00:00
-- url     : https://prove2.me/submissions/a3e35351-9046-4e47-b96f-77a7818f92a1

import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_4a.Def_Formalism_HarderNarasimhan_DefsPl
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_f0.hex_f5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PlaceSplit
import Definitions.hex_2c.hex_7d.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_GramBlock
import Definitions.hex_94.hex_99.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtImage
import Theorems.hex_28.hex_c8.Thm_Formalism_HN_mem_place_part_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.HN
namespace Formalism.HN
theorem _root_.solution {P ι : Type*} [Fintype P] [Fintype ι] {v : P}
    {y : EuclideanSpace ℝ (P × ι × Fin 2)} (hy : y ∈ placePart v) :
    ‖y‖ = ‖(WithLp.toLp 2 (htImageCv y v) : EuclideanSpace ℂ ι)‖ := by
  rw [mem_place_part_iff] at hy
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    simp only [PiLp.toLp_apply, htImageCv, Complex.sq_norm, Complex.normSq_apply,
      Real.norm_eq_abs, sq_abs]
    ring
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro q _
    simp [hy (w, q) hw]
  · intro h
    exact absurd (Finset.mem_univ v) h
end Formalism.HN
