-- Prove2me | solution 1 for CompanionTheory.FamilyDerivativeExpansion.DecS.decay_infinite_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:49:06.410197+00:00
-- url     : https://prove2.me/submissions/0d168606-476f-4e42-b49b-5f9930bec0a0

import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Theorems.hex_3f.hex_46.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decay
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_be.hex_13.Thm_Formalism_FourierDecayAlt_P_B1_decay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.FamilyDerivativeExpansion CompanionTheory.FamilyDerivativeExpansion.DecS
namespace CompanionTheory.FamilyDerivativeExpansion.DecS
theorem _root_.solution : DecInf := by
  intro k r ε lam h H _ _ _ σ hl hσ hg hok v0 hv0
  obtain ⟨C, Ws, h1, h2⟩ := decay hl hσ hg hok.2.1 v0 (CompanionTheory.D.gk.admitted.k_finite_smooth k r ε lam H σ hl hσ v0 hv0)
  refine ⟨C, Ws, h1, fun w hw x hx => ?_⟩
  have := h2 (aOf r h - 1) (by linarith) w hw x hx
  rwa [neg_sub] at this
end CompanionTheory.FamilyDerivativeExpansion.DecS
