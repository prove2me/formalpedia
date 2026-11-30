-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.intOE_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:15:24.170134+00:00
-- url     : https://prove2.me/submissions/3ded815e-a719-4c72-93ce-64cbe989b1c4

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution (a : 𝓞 F) : algebraMap F E (algebraMap (𝓞 F) F a) ∈ Formalism.UG.intOE E := by
  have h : IsIntegral ℤ (algebraMap F E (algebraMap (𝓞 F) F a)) :=
    (RingOfIntegers.isIntegral_coe a).map (algebraMap F E).toIntAlgHom
  obtain ⟨y, hy⟩ := IsIntegralClosure.isIntegral_iff (A := 𝓞 E) |>.1 h
  exact ⟨y, hy⟩
end PI.IwaMeasEx.Nrm
