-- Prove2me | solution 1 for P2M_GlobalTheory_KernHol_differentiableOn_inner__8adcd0b368c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:12:16.510558+00:00
-- url     : https://prove2.me/submissions/03b4e63e-58f8-4c90-96b3-8cae6fb9c49f

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_f1.hex_81.Thm_GlobalTheory_KernHol_differentiableOn_kRed
import Theorems.hex_15.hex_32.Thm_GlobalTheory_CanTh_differentiableOn_polyDeriv_param
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.KernHol
theorem _root_.solution (Q : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) {x₂ : Frame X.Ψ r}
    (h₂ : x₂ ∈ X.dom) : DifferentiableOn ℂ
      (fun p : Frame X.Ψ r × (Fin n → Fin g → ℂ) => inner₂ X hr idx Q p.1 x₂ p.2)
      (X.dom ×ˢ Set.univ) :=
  CanTh.differentiableOn_polyDeriv_param ((FourierCoefficientDomain.isOpen_dom X).prod isOpen_univ)
    (differentiableOn_kRed X idx h₂) Q _ 0
end GlobalTheory.KernHol
