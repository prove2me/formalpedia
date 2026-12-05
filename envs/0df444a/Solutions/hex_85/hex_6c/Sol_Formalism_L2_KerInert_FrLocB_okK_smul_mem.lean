-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.okK_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:21.264657+00:00
-- url     : https://prove2.me/submissions/526f49b9-a0f0-42ed-a6ee-86238a9b6211

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_f4.hex_5a.Thm_Formalism_L2_KerInert_FrLocB_isInt_cast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7}
theorem solution (c : 𝓞 D.host.K) {y : D.host.E} (hy : y ∈ AAs D) : ((c : D.host.K)) • y ∈ AAs D := by
  have hint : IsIntegral ℤ (((c : D.host.K) : D.host.E)) := by
    have h := (NumberField.RingOfIntegers.isIntegral_coe c).algebraMap (B := D.host.E)
    rw [IntermediateField.algebraMap_apply] at h
    exact isInt_cast h
  have he : algebraMap (𝓞 D.host.E) D.host.E (IsIntegralClosure.mk' (𝓞 D.host.E) _ hint) =
      ((c : D.host.K) : D.host.E) := IsIntegralClosure.algebraMap_mk' _ _ _
  have h := Submodule.smul_mem (AAs D) (IsIntegralClosure.mk' (𝓞 D.host.E) _ hint) hy
  rw [Algebra.smul_def, he] at h
  rwa [Algebra.smul_def, IntermediateField.algebraMap_apply]
