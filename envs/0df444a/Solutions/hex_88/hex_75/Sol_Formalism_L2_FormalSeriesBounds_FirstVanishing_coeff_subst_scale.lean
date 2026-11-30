-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstVanishing.coeff_subst_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:13:49.091821+00:00
-- url     : https://prove2.me/submissions/ad940d09-41fd-43bf-be12-966eb4866a98

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.FirstVanishing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.FirstVanishing
theorem _root_.solution {dd : ℕ} (f : MvPowerSeries (Fin dd) C) (U : Fin dd → C) (c : C) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (fun j => (c * U j) • (MvPowerSeries.X () : PowerSeries C)) f) =
      c ^ n * PowerSeries.coeff n (MvPowerSeries.subst (fun j => U j • (MvPowerSeries.X () : PowerSeries C)) f) := by
  have hX0 : ∀ (a : C) (s : Unit), MvPowerSeries.constantCoeff (a • (MvPowerSeries.X s : PowerSeries C)) = 0 := by
    intro a s
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_X, mul_zero]
  have hU : MvPowerSeries.HasSubst (fun j => U j • (MvPowerSeries.X () : PowerSeries C)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => hX0 _ _
  have hc : MvPowerSeries.HasSubst ((fun _ : Unit => c) • (MvPowerSeries.X : Unit → PowerSeries C)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => hX0 c s
  have h1 : MvPowerSeries.subst (fun j => (c * U j) • (MvPowerSeries.X () : PowerSeries C)) f =
      MvPowerSeries.subst ((fun _ : Unit => c) • (MvPowerSeries.X : Unit → PowerSeries C))
        (MvPowerSeries.subst (fun j => U j • (MvPowerSeries.X () : PowerSeries C)) f) := by
    rw [MvPowerSeries.subst_comp_subst_apply hU hc]
    congr 1
    funext j
    rw [MvPowerSeries.subst_smul hc, MvPowerSeries.subst_X hc]
    show (c * U j) • (MvPowerSeries.X () : PowerSeries C) = U j • ((c : C) • (MvPowerSeries.X () : PowerSeries C))
    rw [smul_smul, mul_comm]
  rw [h1, ← MvPowerSeries.rescale_eq_subst]
  change MvPowerSeries.coeff (Finsupp.single () n) _ = c ^ n * MvPowerSeries.coeff (Finsupp.single () n) _
  rw [MvPowerSeries.coeff_rescale, Finsupp.prod_single_index (by simp)]
end Formalism.L2.FormalSeriesBounds.FirstVanishing
