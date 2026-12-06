-- Prove2me | solution 2 for Formalism.L2.KerInert.FrLocB.okK_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:19.281797+00:00
-- url     : https://prove2.me/submissions/1c692450-0712-48e4-8822-6d7a92d1f453

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_f4.hex_5a.Thm_Formalism_L2_KerInert_FrLocB_isInt_cast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution (c : 𝓞 D.host.K) {y : D.host.E} (hy : y ∈ AAs D) : ((c : D.host.K)) • y ∈ AAs D := by
  have hint : IsIntegral ℤ (((c : D.host.K) : D.host.E)) := by
    have h := (NumberField.RingOfIntegers.isIntegral_coe c).algebraMap (B := D.host.E)
    rw [IntermediateField.algebraMap_apply] at h
    exact isInt_cast h
  have he : algebraMap (𝓞 D.host.E) D.host.E (IsIntegralClosure.mk' (𝓞 D.host.E) _ hint) =
      ((c : D.host.K) : D.host.E) := IsIntegralClosure.algebraMap_mk' _ _ _
  have h := Submodule.smul_mem (AAs D) (IsIntegralClosure.mk' (𝓞 D.host.E) _ hint) hy
  rw [Algebra.smul_def, he] at h
  rwa [Algebra.smul_def, IntermediateField.algebraMap_apply]
end Formalism.L2.KerInert.FrLocB
