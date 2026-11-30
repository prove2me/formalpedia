-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.sigmaLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:33:52.64315+00:00
-- url     : https://prove2.me/submissions/5ed92af0-b427-4020-99e3-1d6e134258f4

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_6b.hex_eb.Thm_Formalism_L2_Indef_Tree_DepthTie_vw_sig
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (hσ : ∀ v j, O.σ v j = sigAt (Dw := Dw (ι j)) (H := H) (LL := K) Dd (ι j))
    (hnn : ∀ j, O.nnK j = nnKAt (H := H) (LL := K) Dd (ι j)) (hsp : PiSplit (H := H) Dd)
    (hprime : Dd.Q.g1.Prime ∧ Dd.Q.g2.Prime ∧ Dd.Q.q1.Prime ∧ Dd.Q.dd.Prime) : SigmaLevel O := by
  unfold SigmaLevel
  intro w _ _ j
  have key : ∀ v : HeightOneSpectrum (𝓞 K), ∃ s : ℝ, 0 ≤ s ∧
      (vw v (O.σ v j) : ℝ) / (ramw v : ℝ) = O.nn v j + s := by
    intro v
    refine ⟨(padicValNat (plc v) (Nsig Dd.Q (DF (Dw (ι j)) (Dd.aL (ι j))) (DF (Dw (ι j)) (Dd.aF (ι j)))) : ℝ) *
      (ramw v : ℝ) / (ramw v : ℝ), ?_, ?_⟩
    · rw [mul_div_assoc]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rcases eq_or_ne (ramw v : ℝ) 0 with h | h
      · rw [h, div_zero]
      · rw [div_self h]
        exact zero_le_one
    · rw [hσ v j, vw_sig Dd hsp hprime v (Dw (ι j)) (ι j), Formalism.L2.Indef.Tree.OnObj.nn, hnn j, add_div]
  exact ⟨key _, key _⟩
end Formalism.L2.Indef.Tree.DepthTie
