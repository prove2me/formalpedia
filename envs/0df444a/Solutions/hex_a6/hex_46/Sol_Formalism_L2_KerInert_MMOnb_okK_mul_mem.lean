-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.okK_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:26.088995+00:00
-- url     : https://prove2.me/submissions/68c18f5f-7abf-4e13-af87-28fe945a37e5

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour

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
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution (D : D7) (κ : 𝓞 D.host.K) {z : D.host.E} (hz : z ∈ AAs D) :
    (((κ : D.host.K)) : D.host.E) * z ∈ AAs D := by
  have hI : IsIntegral ℤ (((κ : D.host.K)) : D.host.E) := by
    have h0 : IsIntegral ℤ (κ : D.host.K) := κ.2
    exact h0.map (IsScalarTower.toAlgHom ℤ D.host.K D.host.E)
  have := Submodule.smul_mem (AAs D) (⟨(((κ : D.host.K)) : D.host.E), hI⟩ : 𝓞 D.host.E) hz
  exact this
end Formalism.L2.KerInert.MMOnb
