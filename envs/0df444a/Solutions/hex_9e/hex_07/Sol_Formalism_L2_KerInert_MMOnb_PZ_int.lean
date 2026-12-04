-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.PZ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:06.301797+00:00
-- url     : https://prove2.me/submissions/08f11447-c914-4431-bc2d-a839b06a9f86

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution {m : ℤ} (h : PZ p (m : ℚ)) : (p : ℤ) ∣ m := by
  obtain ⟨a, b, hb, hab⟩ := h
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; apply hb; rw [Nat.cast_eq_zero.1 h0]; exact dvd_zero p
  have e : (m * b : ℤ) = p * a := by
    have : (m : ℚ) * b = p * a := by rw [hab]; field_simp
    exact_mod_cast this
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rcases hpz.dvd_or_dvd (show (p : ℤ) ∣ m * b from ⟨a, e⟩) with h1 | h1
  · exact h1
  · exact absurd (Int.natCast_dvd_natCast.1 h1) hb
end Formalism.L2.KerInert.MMOnb
