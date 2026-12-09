-- Prove2me | solution 1 for Formalism.L2.DIV.levelThree_bound_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:55.125958+00:00
-- url     : https://prove2.me/submissions/595feded-6ec6-4e6b-82b1-5f81c2e3b9fc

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
import Theorems.hex_5d.hex_0e.Thm_Formalism_L2_DIV_NumDatum_sum_lifts
import Theorems.hex_44.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_Arith_sum_lifts
import Theorems.hex_4f.hex_45.Thm_Formalism_MainNotions_Lnk_sum_lifts
import Theorems.hex_22.hex_43.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_sum_lifts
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
theorem _root_.solution (Zs : DefSub A3.fam3.amb3) (C CH : ℝ) :
    ∑ j, ((Zsc Zs).num C CH).l3 j ≤
      (∑ j, ∑ ρ, (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).pq j *
          (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).w j ρ *
          (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).logOm) +
        (Nd.R.m : ℝ) * (C * (Zsc Zs).l3u) := by
  have hl : ∀ (e : A3.fam3.base3.J ≃ Fin Nd.R.m), ∑ j, ∑ ρ : RPl Nd.R, ((((Nd.R.k : ℝ) + (((e j).1 + 1 : ℕ) : ℝ) - 1) -
      ((Nd.R.m : ℝ) - (((e j).1 + 1 : ℕ) : ℝ))) * Nd.w ((e j).1 + 1) ρ * Nd.logOm) =
      ∑ l ∈ Nd.lifts, ∑ ρ : RPl Nd.R, (((Nd.R.k : ℝ) + (l : ℝ) - 1) - ((Nd.R.m : ℝ) - (l : ℝ))) * Nd.w l ρ * Nd.logOm :=
    fun e => Nd.sum_lifts (fun l => ∑ ρ : RPl Nd.R, (((Nd.R.k : ℝ) + (l : ℝ) - 1) - ((Nd.R.m : ℝ) - (l : ℝ))) * Nd.w l ρ * Nd.logOm) e
  have hc : (Fintype.card A3.fam3.base3.J : ℝ) = (Nd.R.m : ℝ) := by rw [Fintype.card_congr eJ, Fintype.card_fin]
  show ∑ j, ((Zsc Zs).l3m j + C * (Zsc Zs).l3u) ≤ _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  have e1 : ∑ j, (Zsc Zs).l3m j = ∑ l ∈ Nd.lifts, ∑ ρ : RPl Nd.R,
      (((Nd.R.k : ℝ) + (l : ℝ) - 1) - ((Nd.R.m : ℝ) - (l : ℝ))) * Nd.w l ρ * Nd.logOm := by
    rw [← hl eJz]
    exact Finset.sum_congr rfl fun j _ => hZ.l3m Zs j
  have e2 : ∑ j, ∑ ρ, (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).pq j *
          (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).w j ρ *
          (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).logOm = ∑ l ∈ Nd.lifts, ∑ ρ : RPl Nd.R,
      (((Nd.R.k : ℝ) + (l : ℝ) - 1) - ((Nd.R.m : ℝ) - (l : ℝ))) * Nd.w l ρ * Nd.logOm := hl eJ
  rw [e1, e2]
end Formalism.L2.DIV
