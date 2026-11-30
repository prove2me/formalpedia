-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.alg_pi_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:45:48.053669+00:00
-- url     : https://prove2.me/submissions/4ae03f55-aaf2-435f-8823-12890b67af59

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
  {Dw : ℕ → Datum H} (Xo : ∀ j, Moduli (Dw j) l) (c : Coeff l) [StarRing (𝓞 E)] (Dd : DepData E)
variable {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 c.F) (𝓞 K)] [Algebra (𝓞 E) K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  (O : OnObj S P oc) (ι : Bs.J → ℕ)
omit [StarRing K] [StarRing (𝓞 E)]
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (hsp : PiSplit (H := H) Dd) (hprime : Dd.Q.g1.Prime ∧ Dd.Q.g2.Prime) :
    (algebraMap (𝓞 E) K (Dd.pi 0) * algebraMap (𝓞 E) K (H.bar (Dd.pi 0)) = (Dd.Q.g1 : K)) ∧
    (algebraMap (𝓞 E) K (Dd.pi 1) * algebraMap (𝓞 E) K (H.bar (Dd.pi 1)) = (Dd.Q.g2 : K)) ∧
    algebraMap (𝓞 E) K (Dd.pi 0) ≠ 0 ∧ algebraMap (𝓞 E) K (H.bar (Dd.pi 0)) ≠ 0 ∧
    algebraMap (𝓞 E) K (Dd.pi 1) ≠ 0 ∧ algebraMap (𝓞 E) K (H.bar (Dd.pi 1)) ≠ 0 := by
  obtain ⟨h0, h1⟩ := hsp
  have e0 : algebraMap (𝓞 E) K (Dd.pi 0) * algebraMap (𝓞 E) K (H.bar (Dd.pi 0)) = (Dd.Q.g1 : K) := by
    rw [← map_mul, h0, map_natCast]
  have e1 : algebraMap (𝓞 E) K (Dd.pi 1) * algebraMap (𝓞 E) K (H.bar (Dd.pi 1)) = (Dd.Q.g2 : K) := by
    rw [← map_mul, h1, map_natCast]
  have n0 : (Dd.Q.g1 : K) ≠ 0 := Nat.cast_ne_zero.mpr hprime.1.ne_zero
  have n1 : (Dd.Q.g2 : K) ≠ 0 := Nat.cast_ne_zero.mpr hprime.2.ne_zero
  rw [← e0] at n0
  rw [← e1] at n1
  exact ⟨e0, e1, left_ne_zero_of_mul n0, right_ne_zero_of_mul n0, left_ne_zero_of_mul n1,
    right_ne_zero_of_mul n1⟩
end Formalism.L2.Indef.Tree.DepthTie
