-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.crudeRam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:02.926137+00:00
-- url     : https://prove2.me/submissions/433a7670-90c0-4db5-a5ea-982062b79b19

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_e4.hex_62.Thm_Formalism_L2_Indef_Tree_DepthTie_resChar_below
import Theorems.hex_e2.hex_f4.Thm_Formalism_L2_Indef_Tree_DepthTie_one_le_ramOver_below
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_05.hex_44.Thm_Formalism_EigenvalueLevelCeiling_plc_conjPl
import Theorems.hex_25.hex_02.Thm_Formalism_EigenvalueLevelCeiling_plc_prime
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_62.hex_30.Thm_Formalism_L2_Pj_nuW_le_crude
import Theorems.hex_18.hex_f5.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_plc_prime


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
theorem _root_.solution (_hstar : ∀ a : 𝓞 E, star a = H.bar a) (hEx : ∀ j, IntChartEx (Xo (ι j)) c)
    (hSat : ∀ j, ChartSaturated (Xo (ι j)) c) (hDom : ∀ j, DomW (Dw (ι j)) (Dd.aL (ι j)))
    (hcard : ∀ j, Fintype.card (Lt1 (Dw (ι j))) ≤ Dd.nW (ι j)) :
    CrudeRam O (nuWT Xo c Dd ι) (fun j => (DF (Dw (ι j)) (Dd.aL (ι j)) : ℝ)) := by
  have key : ∀ v j, nuWT Xo c Dd ι v j ≤ (DF (Dw (ι j)) (Dd.aL (ι j)) : ℝ) / ((plc v : ℝ) - 1) := by
    intro v j
    have hb := nuW_le_crude (hEx j) (hSat j) (placeBelow (K := c.F) v) l.M (Dd.aL (ι j)) (Dd.nW (ι j)) (hDom j) (hcard j)
    have hl := resChar_below (F := c.F) v
    have hp := plc_prime v
    have hp2 : (2 : ℝ) ≤ (plc v : ℝ) := by exact_mod_cast hp.two_le
    have he : (0 : ℝ) < (e2 c v : ℝ) := by exact_mod_cast (one_le_ramOver_below (F := c.F) v).2
    have hcb : (0 : ℝ) ≤ crudeBd (placeBelow (K := c.F) v) (DF (Dw (ι j)) (Dd.aL (ι j))) := by
      unfold crudeBd
      rw [hl]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
    have hcb' : (0 : EReal) ≤ (crudeBd (placeBelow (K := c.F) v) (DF (Dw (ι j)) (Dd.aL (ι j))) : EReal) := by
      exact_mod_cast hcb
    rw [max_eq_right hcb'] at hb
    have ht := EReal.toReal_le_toReal hb (ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_max_left _ _)) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at ht
    unfold crudeBd at ht
    rw [hl] at ht
    unfold nuWT nuWAt
    rw [div_le_iff₀ he]
    unfold e2
    calc _ ≤ _ := ht
      _ = _ := by ring
  intro w _ _ j
  refine ⟨key w j, ?_⟩
  have := key (conjPl w) j
  rwa [plc_conjPl] at this
end Formalism.L2.Indef.Tree.DepthTie
