-- Prove2me | solution 1 for Formalism.L2.Th1.Top.matrix_entries_translate_of_cm_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:13:52.910531+00:00
-- url     : https://prove2.me/submissions/974fa338-71e7-49c5-87f1-7215239d64b3

import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementJ
import Definitions.hex_cd.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementE
import Definitions.hex_d7.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementF
import Definitions.hex_45.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryOrth7
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
import Theorems.hex_db.hex_02.Thm_Formalism_L2_Th1_Top_HAux_data
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.H (CmOK)
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hX : MatrixEntriesSharpCM) (hN : LTNormExists) (hK : uniformGaussModelConditionEquivalent) : MatrixEntriesSharpTranslate := by
  unfold MatrixEntriesSharpTranslate MatrixEntriesSharpCM at *
  intro hLS hKE a₀ b₀ c₀ dK ha hdK hOK l _ h5 hld hsq ι g2 g3 ε hgood hε hcoef
  obtain ⟨hsf, hd4, hcm⟩ := HAux.data ha hdK hOK
  obtain ⟨s2, hs2, ⟨c, hc, hg2, hg3, hs2e⟩, hrest⟩ :=
    hX dK (Formalism.L2.Th1.F.cmPair a₀ b₀ dK ha hdK) hsf hd4 hcm l h5 hld hsq ι g2 g3 ε hgood hε hcoef
  obtain ⟨lam, hlam, hLT⟩ := hN l (Formalism.L2.Th1.F.cmPair a₀ b₀ dK ha hdK) ι g2 g3 s2 ε c hc hε hg2 hg3 hs2e
  refine ⟨s2, lam, hlam, hs2, hLT, ?_⟩
  intro n _ _ h Λ g₀ hLat
  obtain ⟨κ, hκ0, hκalg, hκn, hθ⟩ := hK hLS hKE a₀ b₀ c₀ dK ha hdK lam hlam hOK n h Λ g₀ hLat
  refine ⟨κ, hκ0, hκalg, hκn, fun θ hθmem heq => ?_⟩
  obtain ⟨g₁, hiso, hidx, hK1⟩ := hθ θ hθmem heq l h5 ι
  refine ⟨g₁, hiso, hidx, ?_⟩
  intro t N hN0 hlN hNt σ hσ γ B' hfr F hF d N0 N1 _ hd2 hde hx ιr _ _ om oms how htr hζ f f' hhyp
  have hcurve := hK1 g2 g3 ε s2 hLT hgood.2.2.1 hgood.2.2.2.1 hgood.2.2.2.2.1 hε hcoef t N hN0 hlN hNt σ γ B' hfr
  exact hrest σ hσ F hF d N0 N1 hd2 hde hx ιr om oms how htr hζ n f f' hhyp _ γ hfr.1 hcurve
end Formalism.L2.Th1.Top
