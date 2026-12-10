-- Prove2me | solution 1 for Formalism.L2.Col.qdf_gl_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:14.160554+00:00
-- url     : https://prove2.me/submissions/46d8468f-d58c-4fb5-93f5-b7e841df59df

import Definitions.hex_37.hex_2e.Def_Formalism_LocalToGlobal_Columns_TwQTop
import Definitions.hex_c8.hex_c6.Def_Formalism_LocalToGlobal_Columns_MemLocPOfSmul
import Definitions.hex_7d.hex_e0.Def_Formalism_LocalToGlobal_Columns_TwQLat
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG Formalism.HermitianLatticesTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
namespace Formalism.L2.Col
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin n) R) :
    (((bc f A)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map f := by
  rw [← map_inv]
  rfl
end Formalism.L2.Col
