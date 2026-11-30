-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.tau_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:16:55.144846+00:00
-- url     : https://prove2.me/submissions/1b32dd44-9fc9-4dad-bbee-1dc965b364dd

import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
theorem _root_.solution (τ : E →+* ℂ) (y : E) : τ (cc y) = conj (τ y) :=
  NumberField.IsCMField.complexEmbedding_complexConj E τ y
end ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
