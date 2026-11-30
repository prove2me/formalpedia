-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.bilinAt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:25.956846+00:00
-- url     : https://prove2.me/submissions/a73f0b0b-a43f-43fc-9e82-31a29cfec2cc

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_f8.hex_6d.Thm_Formalism_MainNotions_ColumnSystems_Pf_segForm_bilin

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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ) : BilinAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hC j n al be β hSm a η
  classical
  have hT : ∀ i b, b ∉ Finset.univ.image β → al i b = 0 := by
    intro i b hb
    refine (hSm.2.1 i b fun hbi => hb ?_).1
    rw [hbi]
    exact Finset.mem_image_of_mem β (Finset.mem_univ i)
  rw [segForm_bilin X.p X.m (X.seg C0 CE1 CE2 j) (Finset.univ.image β) al be hT a η]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [hSm.2.2.1 i l (Ne.symm hl), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
end Formalism.MainNotions.ColumnSystems.Pf
