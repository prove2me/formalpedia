-- Prove2me | solution 1 for Formalism.L2.DIV.resS_oToS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:41:16.637874+00:00
-- url     : https://prove2.me/submissions/f740ee84-400f-4df2-baa8-9bdbab6b0129

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (PP : Pl E) (a : 𝓞 E) : resS F PP (oToS F E a) = Ideal.Quotient.mk PP.asIdeal a := by
  unfold resS
  rw [RingHom.comp_apply]
  show (RingEquiv.ofBijective (cmpS F PP.asIdeal) _).symm _ = _
  rw [RingEquiv.symm_apply_eq]
  rfl
end Formalism.L2.DIV
