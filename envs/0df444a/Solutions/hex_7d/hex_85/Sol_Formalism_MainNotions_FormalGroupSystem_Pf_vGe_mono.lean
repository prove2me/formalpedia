-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGe_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:33.390566+00:00
-- url     : https://prove2.me/submissions/fb83cf83-caeb-4b63-856b-d1446877837d

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_def
import Theorems.hex_b9.hex_99.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ceil_mono
import Theorems.hex_a0.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_iff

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
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {j : ℕ} {F : X.Fm j} {g g' : ℝ} (h : g' ≤ g)
    (hF : X.vGe j F g) : X.vGe j F g' := by
  obtain ⟨F0, h0, rfl⟩ := (vGe_iff X).1 hF
  have hc : ⌈g' * (X.eO : ℝ)⌉ ≤ ⌈g * (X.eO : ℝ)⌉ := ceil_mono X h
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hc)
  refine (vGe_iff X).2 ⟨X.vp ^ k • F0, (X.Int j).smul_mem _ h0, ?_⟩
  have e : ⌈g * (X.eO : ℝ)⌉ = ⌈g' * (X.eO : ℝ)⌉ + k := by omega
  rw [← algebraMap_smul X.G.Kf (X.vp ^ k) F0, smul_smul]
  congr 1
  rw [vsc_def, vsc_def, e, zpow_add₀ (piK_ne X hfr), zpow_natCast, map_pow]
end Formalism.MainNotions.FormalGroupSystem.Pf
