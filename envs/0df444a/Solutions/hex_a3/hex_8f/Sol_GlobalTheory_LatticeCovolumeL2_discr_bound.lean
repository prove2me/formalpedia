-- Prove2me | solution 1 for GlobalTheory.LatticeCovolumeL2.discr_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:12:58.388152+00:00
-- url     : https://prove2.me/submissions/e5f6f7b1-93ca-4ab9-9cf4-b147dc0099e4

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_15.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLineBasis
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
import Theorems.hex_89.hex_4e.Thm_GlobalTheory_LatticeCovolumeL2_discr_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LatticeCovolumeL2
namespace GlobalTheory.LatticeCovolumeL2
theorem _root_.solution {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = Module.finrank ℚ E) (b : ι → E)
    (h : ∀ c : 𝓞 E, (c : E) ∈ Submodule.span ℤ (Set.range b)) :
    Algebra.discr ℚ b ≠ 0 ∧ |Algebra.discr ℚ b| ≤ |((NumberField.discr E : ℤ) : ℚ)| := by
  classical
  let f : Module.Free.ChooseBasisIndex ℤ (𝓞 E) ≃ ι := Fintype.equivOfCardEq (by
    rw [hι, Module.finrank_eq_card_basis (integralBasis E)])
  have e : Algebra.discr ℚ (integralBasis E ∘ f.symm) = ((NumberField.discr E : ℤ) : ℚ) := by
    rw [Algebra.discr_reindex, coe_discr]
  rw [← e]
  refine discr_le b _ (fun i => ?_) (by rw [e]; exact_mod_cast discr_ne_zero E)
  rw [Function.comp_apply, integralBasis_apply]
  exact h _
end GlobalTheory.LatticeCovolumeL2
