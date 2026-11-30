-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.partners_factors_at_of_smith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:49.063544+00:00
-- url     : https://prove2.me/submissions/e3f62cdc-a701-4e37-b84e-99930861e9b6

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_55.hex_6d.Thm_Formalism_MainNotions_ColumnSystems_Pf_blockDiag_of_smith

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
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ} (hSm : SmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc)
    (hCn : CountSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) : PartnersToFactorsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hc j Dj L₁ hD hG
  obtain ⟨n, al, be, β, hd⟩ := hSm X W Qq O Kf ι σ jO w hS hH hc j
  exact blockDiag_of_smith hS.2.1 hS.1.w_sq _ _ hd hD _
    (hCn X W Qq O Kf ι σ jO w hS hH hc j Dj L₁ hD hG n al be β hd)
end Formalism.MainNotions.ColumnSystems.Pf
