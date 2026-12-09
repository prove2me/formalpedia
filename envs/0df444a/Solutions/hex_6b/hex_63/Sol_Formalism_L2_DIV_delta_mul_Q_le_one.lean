-- Prove2me | solution 1 for Formalism.L2.DIV.delta_mul_Q_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:37:48.828881+00:00
-- url     : https://prove2.me/submissions/22b580cd-9b19-4f48-b61c-7e9e6c663328

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_64.hex_91.Thm_GZeroLogBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {Nd : NumDatum} {eJz : A3.fam3.base3.J ≃ Fin Nd.R.m} {Nc : ℝ}
  {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
variable (hZ : ClosedScale3 A3 Nd eJz Nc Zsc)
  (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (δ : Code Nd) (Tl : ℕ) (lam0 C0 ce Ch Sw C1 : ℝ) (H : Nd.NumFacts δ Nc lam0 C0 ce Ch Sw C1)
include hZ
namespace Formalism.L2.DIV
theorem _root_.solution (Zs : DefSub A3.fam3.amb3) (C CH Q : ℝ)
    (hg : 24 * (Nd.R.f : ℝ) * (Nd.R.r : ℝ) * Q ≤ ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ)) :
    3 * ((Zsc Zs).num C CH).de * Q ≤ 1 := by
  show 3 * (Zsc Zs).de * Q ≤ 1
  rw [hZ.de]
  have hg0 : (0 : ℝ) < ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ) := by
    have h0 := (Nd.g_prime 0).pos
    have h1 := (Nd.g_prime 1).pos
    exact_mod_cast (lt_min h0 h1)
  rw [show 3 * (8 * (Nd.R.f : ℝ) * (Nd.R.r : ℝ) / ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ)) * Q =
    (24 * (Nd.R.f : ℝ) * (Nd.R.r : ℝ) * Q) / ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ) by ring]
  rw [div_le_one hg0]
  exact hg
end Formalism.L2.DIV
