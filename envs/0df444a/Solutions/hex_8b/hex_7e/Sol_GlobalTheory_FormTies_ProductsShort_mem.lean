-- Prove2me | solution 1 for GlobalTheory.FormTies.ProductsShort.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:02:15.055659+00:00
-- url     : https://prove2.me/submissions/5107102d-f075-4625-8e12-f09ec3fd96b2

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain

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
open GlobalTheory GlobalTheory.FormTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
variable {D : D7}
variable {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace GlobalTheory.FormTies
namespace ProductsShort
theorem _root_.solution {X : WeightAlgebra.PJ D B P6 j} {ka wL wF : WeightFamilies.Wt D j} {T : ℕ} (h : ProductsShort X ka wL wF T)
    {F : B.Cusp j ka} (hF : X.inc ka F ∈ thetaPlain X ka wL wF T) : F ∈ X.shortTh ka := by
  obtain ⟨G, hG, e⟩ := Submodule.mem_map.1 (h hF)
  exact X.inc_inj ka e ▸ hG
end ProductsShort
end GlobalTheory.FormTies
