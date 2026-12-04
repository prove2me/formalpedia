-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.sigR_inclE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:43.004106+00:00
-- url     : https://prove2.me/submissions/e44006fb-f7ca-45c9-909c-e7859671db22

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id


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
theorem _root_.solution (R : Type) [CommRing R] [Algebra (fixF E) R] (e : E) :
    PI.UnitaryApproxDefs.sigR (sig E) R (PI.UnitaryApproxDefs.inclE (F := fixF E) R e) =
      PI.UnitaryApproxDefs.inclE (F := fixF E) R (star e) := by
  show Algebra.TensorProduct.map (sig E) (AlgHom.id (fixF E) R) (e ⊗ₜ 1) = star e ⊗ₜ 1
  rw [Algebra.TensorProduct.map_tmul]
  rfl
end Formalism.L2.KerInert.WAP
