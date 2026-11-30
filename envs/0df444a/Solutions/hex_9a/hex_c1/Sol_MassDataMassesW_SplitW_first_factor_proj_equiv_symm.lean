-- Prove2me | solution 1 for MassDataMassesW.SplitW.first_factor_proj_equiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:09:24.239182+00:00
-- url     : https://prove2.me/submissions/90f851ed-5b7f-466e-a96b-a17a74a02475

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Theorems.hex_68.hex_75.Thm_MassDataMassesW_SplitW_QQ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
namespace MassDataMassesW.SplitW
theorem _root_.solution (p : (R1 ⊗[F] E) × (R2 ⊗[F] E)) : q1 R1 R2 ((QQ R1 R2).symm p) = p.1 := by
  have h := QQ_apply R1 R2 ((QQ R1 R2).symm p)
  rw [RingEquiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm
end MassDataMassesW.SplitW
