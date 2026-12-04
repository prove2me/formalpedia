-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.Phi_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:45:41.923712+00:00
-- url     : https://prove2.me/submissions/7e33b600-5116-4947-8d23-b73fe2e75509

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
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
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (fixF E))) (y e : E) (r : v.adicCompletion (fixF E)) :
    Phi v y (e ⊗ₜ r) = algebraMap (fixF E) (v.adicCompletion (fixF E)) (tau y e) * r := by
  show TensorProduct.lid (fixF E) (v.adicCompletion (fixF E)) (LinearMap.rTensor _ (tau y) (e ⊗ₜ r)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.smul_def]
end Formalism.L2.KerInert.WAP
