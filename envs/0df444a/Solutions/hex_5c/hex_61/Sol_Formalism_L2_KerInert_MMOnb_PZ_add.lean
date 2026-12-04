-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.PZ_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:04.191328+00:00
-- url     : https://prove2.me/submissions/28a05c68-4f83-47d6-a386-0fd8b2e0f869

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
theorem _root_.solution {r r' : ℚ} (h : PZ p r) (h' : PZ p r') : PZ p (r + r') := by
  obtain ⟨a, b, hb, rfl⟩ := h
  obtain ⟨a', b', hb', rfl⟩ := h'
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; apply hb; rw [Nat.cast_eq_zero.1 h0]; exact dvd_zero p
  have hb0' : (b' : ℚ) ≠ 0 := by
    intro h0; apply hb'; rw [Nat.cast_eq_zero.1 h0]; exact dvd_zero p
  refine ⟨a * b' + a' * b, b * b', fun h => (hp.out.dvd_mul.1 h).elim hb hb', ?_⟩
  push_cast
  field_simp
end Formalism.L2.KerInert.MMOnb
