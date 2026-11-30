-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.F7.clause5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:14:21.139891+00:00
-- url     : https://prove2.me/submissions/8836050e-7d35-4ffc-a77e-a1034619ebdd

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_e5.hex_91.Thm_Formalism_MainNotions_G_Joints_F7_proj_eq_sum
import Theorems.hex_bd.hex_c6.Thm_Formalism_MainNotions_G_Joints_F7_sys_of
import Theorems.hex_35.hex_69.Thm_Formalism_MainNotions_G_Joints_F7_cross_preserve
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F7
open Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory
variable (D : Formalism.BasicNotions.D7) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] (LL : Letters ι) (N : ℕ)
  (Ss : Fin N → Set ι) (hmono : Monotone Ss)
  (ee : Fin N → (Fin n → ℤ) → Module.End (KK O) (MvPolynomial (ι × Fin n) (KK O)))
  (hee : ∀ i lam, IsIsoProj (glOps (KK O) n LL (Ss i)) lam (ee i lam))
include D S0 hG hmono hee
namespace Formalism.MainNotions.G.Joints.F7
theorem _root_.solution : ∀ (T : Finset (Fin N → Fin n → ℤ)) (e : Module.End (KK O) (MvPolynomial (ι × Fin n) (KK O))),
    (∀ t ∈ T, ∀ x ∈ Formalism.MainNotions.tableLineDegreeFive.jointComp (O := O) n LL Ss t, e x = x) →
    (∀ t ∉ T, ∀ x ∈ Formalism.MainNotions.tableLineDegreeFive.jointComp (O := O) n LL Ss t, e x = 0) →
    e = ∑ t ∈ T, (List.ofFn fun i => ee i (t i)).prod := by
  have := dvr_fraction_field_char_zero hG.prime S0
  intro T e h1 h0
  exact proj_eq_sum (fun i => isoSub (glOps (KK O) n LL (Ss i))) ee
    (fun i => sys_of LL D (Ss i) (ee i) (hee i)) (cross_preserve LL D Ss hmono ee hee) T e h1 h0
end Formalism.MainNotions.G.Joints.F7
