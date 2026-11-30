-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.exAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:00:01.16724+00:00
-- url     : https://prove2.me/submissions/2fba9d5f-8d36-4929-a9ef-91a6f2d4d0f0

import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Definitions.hex_dc.hex_7c.Def_Formalism_LocalToGlobal_CharacterGerms_ValueEquationOfProjectors
import Theorems.hex_e7.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_EqOn_prod
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_IsIU_prod
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_b9.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_e
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution : exAt Y (fun _ : Fin dd => (0 : MvPowerSeries τ C)) = fun _ => 0 := by
  funext i
  ext e'
  simp only [exAt]
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => map_zero _)),
    finsum_eq_zero_of_forall_eq_zero]
  · simp
  · intro d
    by_cases hd : d = 0
    · subst hd
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cc_e Y i]
    · obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hd
      have h0 : (d.prod fun s e => (0 : MvPowerSeries τ C) ^ e) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) (zero_pow hs)
      rw [h0, map_zero, smul_zero]
end Formalism.L2.FormalSeriesBounds.VP
