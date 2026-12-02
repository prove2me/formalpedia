-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.toAllS_hRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:16.833468+00:00
-- url     : https://prove2.me/submissions/81904bec-87e2-4814-bd21-c11b3b5bacbe

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_4c.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_VS_cc_expPtS
import Theorems.hex_29.hex_4c.Thm_Formalism_L2_FormalSeriesBounds_VS_hRow_eqS
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_99.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_zero
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_e0.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_subst
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_d3.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_zero
import Theorems.hex_d5.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_zero
import Theorems.hex_71.hex_52.Thm_Formalism_L2_FormalSeriesBounds_VS_toAllS_expPtS
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (o : Orb) : toAllS (I := IS I0) o (mvExp (Y.rawSelf (p o)).hRow) =
    mvExp ((Y.k : C) • ∑ col, HK Y p (lamG Y p o col 0 * ind (o, 0)) (lamG Y p o col 1 * ind (o, 1))) := by
  have hX : ∀ w : WV (IS I0 o), MvPowerSeries.constantCoeff
      ((MvPowerSeries.X (⟨o, w⟩ : WVO (IS I0))) : MvPowerSeries (WVO (IS I0)) C) = 0 :=
    fun w => MvPowerSeries.constantCoeff_X _
  have hcc : MvPowerSeries.constantCoeff (Y.rawSelf (p o)).hRow = 0 := by
    rw [hRow_eqS, MvPowerSeries.smul_eq_C_mul, map_mul, map_sum,
      Finset.sum_eq_zero fun col _ => VP.cc_hAt (Y := Y) (fun i => cc_expPtS Y p o 0 (col, i))
        (fun i => cc_expPtS Y p o 1 (col, i)), mul_zero]
  have hS : MvPowerSeries.HasSubst (fun w : WV (IS I0 o) =>
      ((MvPowerSeries.X (⟨o, w⟩ : WVO (IS I0))) : MvPowerSeries (WVO (IS I0)) C)) := by
    first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero hX
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent fun w => by
          rw [hX w]; exact IsNilpotent.zero
  unfold toAllS
  rw [VP.subst_exp hX hcc, hRow_eqS]
  congr 1
  rw [← MvPowerSeries.coe_substAlgHom hS, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [MvPowerSeries.coe_substAlgHom, VP.hAt_subst (hA := hX) (hu := fun i => cc_expPtS Y p o 0 (col, i))
    (hv := fun i => cc_expPtS Y p o 1 (col, i))]
  show VP.hAt Y _ _ = VP.hAt Y (EK Y p _) (EK Y p _)
  congr 1 <;> funext i <;> exact toAllS_expPtS Y p o _ col i
end Formalism.L2.FormalSeriesBounds.VS
