-- Prove2me | solution 1 for Formalism.L2.KerInert.wa_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:36:24.263612+00:00
-- url     : https://prove2.me/submissions/59c0f77c-0c3b-4142-a5e0-0e0afa8397f9

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert
theorem _root_.solution (p : ℕ) (hp : p.Prime) : ¬ IsUnit (p : 𝓞 E) := by
  intro hu
  have h0 : (p : 𝓞 E) = algebraMap ℤ (𝓞 E) (p : ℤ) := (map_natCast (algebraMap ℤ (𝓞 E)) p).symm
  have h2 := hu.map (Algebra.norm ℤ (S := 𝓞 E))
  rw [h0, Algebra.norm_algebraMap] at h2
  have hd : Module.finrank ℤ (𝓞 E) ≠ 0 := Module.finrank_pos.ne'
  rw [isUnit_pow_iff hd, Int.isUnit_iff] at h2
  have := hp.two_le
  omega
end Formalism.L2.KerInert
