-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ChG.subst_lin_linF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:35:13.999929+00:00
-- url     : https://prove2.me/submissions/f01bdc5c-4b3f-4175-a8e6-3a4f1d891678

import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
import Definitions.hex_21.hex_d3.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSingleSubstOfLowDegree
import Definitions.hex_78.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
import Theorems.hex_eb.hex_ca.Thm_Formalism_L2_FormalSeriesBounds_ChG_cc_lin
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_45.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_smul
import Theorems.hex_0e.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_sum
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.ChG
open VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
namespace Formalism.L2.FormalSeriesBounds.ChG
theorem _root_.solution {Y : FBChart C V O dd} (p : PairData Y d I) (g : Fin 2) (χ : PS C 1 dd) :
    MvPowerSeries.subst (lin p g) (linF (dlogC χ)) =
      ∑ x : I g, p.yOf g χ x • (MvPowerSeries.X x : MvPowerSeries (I g) C) := by
  unfold linF
  rw [subst_sum (cc_lin p g)]
  have h1 : ∀ i : Fin dd, MvPowerSeries.subst (lin p g) (dlogC χ i • (MvPowerSeries.X i : MvPowerSeries (Fin dd) C)) =
      ∑ x : I g, (dlogC χ i * p.u g x i) • (MvPowerSeries.X x : MvPowerSeries (I g) C) := by
    intro i
    rw [subst_smul (cc_lin p g), subst_X (cc_lin p g)]
    unfold lin
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold PairData.yOf
  rw [Finset.sum_smul]
end Formalism.L2.FormalSeriesBounds.ChG
