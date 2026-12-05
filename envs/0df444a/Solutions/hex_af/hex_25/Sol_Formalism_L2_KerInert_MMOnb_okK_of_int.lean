-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.okK_of_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:08:01.309063+00:00
-- url     : https://prove2.me/submissions/1d755bad-6df9-460b-a1f7-29ef5ad463cf

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_e0.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_bE_mem
import Theorems.hex_46.hex_0d.Thm_Formalism_L2_KerInert_MMOnb_bE_isIntegral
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
theorem solution (D : D7) (m1 m2 : ℤ) : ∃ w : 𝓞 D.host.K,
    (((w : D.host.K)) : D.host.E) = (m1 : D.host.E) + (m2 : D.host.E) * D.host.sqd := by
  let bK : D.host.K := ⟨D.host.sqd, FL.bE_mem D⟩
  have hbK : IsIntegral ℤ bK := by
    have hinj : Function.Injective (IsScalarTower.toAlgHom ℤ D.host.K D.host.E) := (algebraMap D.host.K D.host.E).injective
    rw [← isIntegral_algHom_iff _ hinj]
    exact bE_isIntegral D
  let bO : 𝓞 D.host.K := ⟨bK, hbK⟩
  refine ⟨(m1 : 𝓞 D.host.K) + (m2 : 𝓞 D.host.K) * bO, ?_⟩
  have e : ((((m1 : 𝓞 D.host.K) + (m2 : 𝓞 D.host.K) * bO : 𝓞 D.host.K) : D.host.K) : D.host.E) =
      algebraMap D.host.K D.host.E (algebraMap (𝓞 D.host.K) D.host.K ((m1 : 𝓞 D.host.K) + (m2 : 𝓞 D.host.K) * bO)) := rfl
  rw [e]
  simp only [map_add, map_mul, map_intCast]
  rfl
