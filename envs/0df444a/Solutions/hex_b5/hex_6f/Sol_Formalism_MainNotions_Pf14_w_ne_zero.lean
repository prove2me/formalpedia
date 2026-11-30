-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.w_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:14:18.824551+00:00
-- url     : https://prove2.me/submissions/3dea4334-002c-4fe7-9624-4489a3052a84

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (hS : HidaSetting p n' W Qq O Kf ι σ j w) :
    algebraMap O Kf w ≠ 0 := by
  intro h
  have := hS.frac_alt
  have h2 : algebraMap O Kf ((p : ℕ) : O) = 0 := by
    rw [← hS.w_sq, map_pow, h, zero_pow two_ne_zero]
  have h3 : ι (algebraMap W Qq ((p : ℕ) : W)) = 0 := by
    rw [hS.ι_comp, map_natCast j]
    exact h2
  have h4 : algebraMap W Qq ((p : ℕ) : W) = 0 := (map_eq_zero ι).mp h3
  have h5 : ((p : ℕ) : W) = 0 := IsFractionRing.injective W Qq (by rw [h4, map_zero])
  exact hS.p_unif.ne_zero h5
end Formalism.MainNotions.Pf14
