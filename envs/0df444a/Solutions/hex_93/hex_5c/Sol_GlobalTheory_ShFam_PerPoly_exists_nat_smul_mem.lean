-- Prove2me | solution 1 for GlobalTheory.ShFam.PerPoly.exists_nat_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:21:12.956774+00:00
-- url     : https://prove2.me/submissions/8ad7b2cd-54f2-4a51-92fb-8b3e91a2aa21

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsPolynomialGrowthLatticeVectorArcStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsBoundedOutsideCmTypeOfDefiniteArcLiftStatement
import Definitions.hex_b8.hex_5e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerFurther
import Definitions.hex_c0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeSpecializationUniformBound
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_NatSmulIntegral_exists_nat_smul_mem
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_SelfDualIsom_exists_nat_smul_mem
import Theorems.hex_47.hex_a5.Thm_UpperTheory_Reformulated_B_Ga5b_exists_nat_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerPoly
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ShFam.PerPoly
theorem _root_.solution {N : ℕ} (X : Data E N) (v : Fin N → E) :
    ∃ n : ℕ, 0 < n ∧ (n : E) • v ∈ X.Λ :=
  _root_.UpperTheory.Reformulated.B.Ga5b.exists_nat_smul_mem X v
end GlobalTheory.ShFam.PerPoly
