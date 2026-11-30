-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_Rp_le_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:02:14.845029+00:00
-- url     : https://prove2.me/submissions/f9709513-9db8-4fe9-8197-625af2fa384f

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (Y : Pend X) (E : ea_NormExt Y) : Rp p E.K' E.vp ≤ ea_ball E.K' := by
  unfold Rp
  rw [Subring.closure_le]
  rintro x (⟨y, rfl⟩ | hx)
  · show ‖algebraMap (K0 p) E.K' (algebraMap (WW p) (K0 p) y)‖ ≤ 1
    rw [IsScalarTower.algebraMap_apply (K0 p) Y.Kc E.K']
    exact (E.ball _).2 (Y.witt_mem_integers_Cp y)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    show ‖E.vp‖ ≤ 1
    have hn : p ^ 2 - 1 ≠ 0 := by
      have := hp.out.two_le
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    have h1 : ‖E.vp‖ ^ (p ^ 2 - 1) ≤ 1 := by
      rw [← norm_pow, E.vp_pow, E.norm_p]
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
      exact inv_le_one_of_one_le₀ this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1 h1
end Formalism.MainNotions.FormalGroupSystem.Pf
