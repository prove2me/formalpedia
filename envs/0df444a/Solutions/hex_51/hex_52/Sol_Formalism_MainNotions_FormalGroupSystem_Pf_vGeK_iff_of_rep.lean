-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_iff_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:51.819651+00:00
-- url     : https://prove2.me/submissions/f69c52be-6b54-4ff7-9794-fad4f1aaeecf

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_def
import Theorems.hex_a0.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_iff
import Theorems.hex_3e.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_of_zpow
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {N : ℤ} (hx : Rep X x N) (g : ℝ) :
    X.vGeK x g ↔ g * (X.eO : ℝ) ≤ N := by
  haveI := hfr
  obtain ⟨u, rfl⟩ := hx
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (vGeK_iff X).1 h
    rw [vsc_def] at ha
    by_contra hlt
    push_neg at hlt
    have hc : N < ⌈g * (X.eO : ℝ)⌉ := Int.lt_ceil.mpr hlt
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hc.le)
    have e : ⌈g * (X.eO : ℝ)⌉ = N + k := by omega
    have hk1 : k ≠ 0 := by omega
    rw [e, zpow_add₀ (piK_ne X hfr), zpow_natCast, mul_assoc] at ha
    have ha' := mul_left_cancel₀ (zpow_ne_zero N (piK_ne X hfr)) ha
    have ha'' : algebraMap X.G.O X.G.Kf (X.vp ^ k * a) = algebraMap X.G.O X.G.Kf (u : X.G.O) := by
      rw [map_mul, map_pow]
      exact ha'
    have hO := IsFractionRing.injective X.G.O X.G.Kf ha''
    apply X.unif.not_isUnit
    have hU : IsUnit (X.vp ^ k * a) := by
      rw [hO]
      exact u.isUnit
    exact isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ hk1) a) hU
  · intro h
    exact vGeK_of_zpow X hfr (u : X.G.O) h rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
