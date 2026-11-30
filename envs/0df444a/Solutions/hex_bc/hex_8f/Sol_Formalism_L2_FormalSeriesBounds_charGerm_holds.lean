-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.charGerm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:34.537542+00:00
-- url     : https://prove2.me/submissions/5095f5c8-60b1-4444-8f02-9dd2a4731347

import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
import Definitions.hex_21.hex_d3.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSingleSubstOfLowDegree
import Definitions.hex_78.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
import Theorems.hex_91.hex_05.Thm_Formalism_L2_FormalSeriesBounds_ChG_integralSeries_uncurry_one
import Theorems.hex_eb.hex_ca.Thm_Formalism_L2_FormalSeriesBounds_ChG_cc_lin
import Theorems.hex_a6.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_ChG_subst_lin_linF
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3b.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_AbstractGermZero_upG_subst
import Theorems.hex_f5.hex_27.Thm_Formalism_L2_FormalSeriesBounds_ChG_chi_exp
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_25.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_FormalGermZero_sys_P
import Theorems.hex_ab.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_VP_IntS_X
import Theorems.hex_2f.hex_8a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_X
import Theorems.hex_b9.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_e
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_f7.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_78.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_linF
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
open ChG VP
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : CharGermSt := by
  intro C _ _ V O _ _ dd Y d _ I _ p Hc χ hχ g S t ht
  obtain ⟨P, hP0, hPI, -, hPt⟩ := FormalGermZero.sys_P Y p (Hc g) (S g)
  have ht0 : ∀ g c, MvPowerSeries.constantCoeff (t g c) = 0 := fun g c => (ht g).1 c
  have hI : IntS V (MvPowerSeries.subst P (un1 χ)) := IntS.subst hP0 hPI (integralSeries_uncurry_one hχ.1)
  have key : MvPowerSeries.subst (t g) (MvPowerSeries.subst P (un1 χ)) =
      mvExp (∑ x : I g, p.yOf g χ x • (MvPowerSeries.X x : MvPowerSeries (I g) C)) := by
    rw [subst_subst hP0 (ht0 g)]
    have h1 : (fun j => MvPowerSeries.subst (t g) (P j)) = fun j => MvPowerSeries.subst (lin p g) (e Y j) := by
      funext j
      exact hPt (t g) (ht g) j
    rw [h1, ← subst_subst (cc_e Y) (cc_lin p g)]
    show MvPowerSeries.subst (lin p g) (Psi Y χ) = _
    rw [chi_exp Y hχ, subst_exp (cc_lin p g) (constantCoeff_linF _), subst_lin_linF]
  refine ⟨upG g (MvPowerSeries.subst P (un1 χ)), ?_, ?_⟩
  · exact IntS.subst (fun _ => cc_X _) (fun _ => IntS_X _) hI
  · rw [AbstractGermZero.upG_subst t ht0 g, key]
end Formalism.L2.FormalSeriesBounds
