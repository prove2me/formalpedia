-- Prove2me | solution 1 for GlobalTheory.Cartier.CartierDiv.VanishesOn.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:07:02.259262+00:00
-- url     : https://prove2.me/submissions/dee24f6f-0bf4-4276-a305-b9ddb3631a9c

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Theorems.hex_51.hex_fc.Thm_GlobalTheory_Cartier_CartierDiv_generatesAt_genericPoint
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic
open GlobalTheory GlobalTheory.Cartier
open GlobalTheory.Cartier.CartierDiv
variable {X : Scheme.{0}} [IsIntegral X] (k : Type) [Field k] [Algebra k X.functionField]
  (D : CartierDiv X) (V : Set X.functionField)
variable {k D V}
namespace GlobalTheory.Cartier.CartierDiv
namespace VanishesOn
theorem _root_.solution {f : X.functionField} (h : D.VanishesOn f Set.univ) : f = 0 :=
  by_contra fun hf => (vanishesAt_iff.1 (h _ trivial)).2 (D.generatesAt_genericPoint hf)
end VanishesOn
end GlobalTheory.Cartier.CartierDiv
