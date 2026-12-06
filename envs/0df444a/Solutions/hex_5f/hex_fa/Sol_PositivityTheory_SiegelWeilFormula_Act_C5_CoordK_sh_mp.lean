-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.sh_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:29.628693+00:00
-- url     : https://prove2.me/submissions/2f37dc04-e16f-4533-addd-78c86e5c2c64

import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Definitions.hex_94.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableProdSub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp
import Theorems.hex_a1.hex_2f.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_shear_mp__954a6ee27f4c
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {U N Z N' : Type} [AddCommGroup U] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup N']
  [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Z] [MeasurableSpace N']
  [MeasurableAdd₂ U] [MeasurableAdd₂ N] [MeasurableAdd₂ Z] [MeasurableAdd₂ N'] [MeasurableNeg Z] [MeasurableSub₂ Z]
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution {τ : U × N' → Z} (hτ : Measurable τ) (l : Measure N') (νu : Measure U) (μZ : Measure Z) [SFinite l]
    [SFinite νu] [SFinite μZ] [μZ.IsAddRightInvariant] :
    MeasurePreserving (sh τ hτ) (l.prod (νu.prod μZ)) (l.prod (νu.prod μZ)) := by
  have h1 := (measurePreserving_prodAssoc l νu μZ).symm
  have h2 := shear_mp' (l.prod νu) μZ (fun p : N' × U => τ (p.2, p.1)) (hτ.comp (measurable_snd.prodMk measurable_fst))
  have h3 := measurePreserving_prodAssoc l νu μZ
  have e : (sh τ hτ : N' × (U × Z) → N' × (U × Z)) =
      (MeasurableEquiv.prodAssoc) ∘ (fun p : (N' × U) × Z => (p.1, p.2 + τ (p.1.2, p.1.1))) ∘
        (MeasurableEquiv.prodAssoc (α := N') (β := U) (γ := Z)).symm := by
    funext w; rfl
  rw [e]
  exact h3.comp (h2.comp h1)
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
