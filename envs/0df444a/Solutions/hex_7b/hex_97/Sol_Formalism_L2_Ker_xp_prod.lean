-- Prove2me | solution 1 for Formalism.L2.Ker.xp_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:05:30.884029+00:00
-- url     : https://prove2.me/submissions/502b9d98-e1a6-44f9-9643-43cea46e73fe

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Theorems.hex_d3.hex_b7.Thm_Formalism_L2_Ker_xp_J_locId
import Theorems.hex_a9.hex_b9.Thm_Formalism_L2_Ker_xp_J_zero
import Theorems.hex_b2.hex_51.Thm_Formalism_L2_Ker_xp_J_orth
import Theorems.hex_25.hex_cf.Thm_Formalism_L2_Ker_xp_sgl_orth
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 F))) (x : Eˣ) :
    ((∏ v ∈ T, locId E v x : (AfE F E)ˣ) : AfE F E) = xpJ (xpE T) (x : E) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Units.val_one, xpE, Finset.sum_empty, xp_J_zero]
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, Units.val_mul, ih, xp_J_locId, xp_J_orth (xp_sgl_orth T v hv)]
    unfold xpE
    rw [Finset.sum_insert hv]
end Formalism.L2.Ker
