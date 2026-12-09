-- Prove2me | solution 1 for Formalism.L2.Col.qdf_at_put_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:38:01.814871+00:00
-- url     : https://prove2.me/submissions/e9868344-9c26-4b28-a4f0-5ccf5e83ddb0

import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_41.hex_14.Def_Formalism_LocalToGlobal_Columns_TwQSurj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self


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
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
namespace Formalism.L2.Col
theorem _root_.solution (q : QLoc hc n Q Θ) (P : Q) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (g : GL (Fin n) (E ⊗[F] (qv F P.1).adicCompletion F)) :
    q.at P (x * rll_put n (qv F P.1) g) = q.at P x * bc ((RingHom.fst _ _).comp (q.sp P).toRingHom) g := by
  show bc _ (bc (prV (E := E) (qv F P.1)) (x * rll_put n (qv F P.1) g)) = _
  rw [map_mul, rll_put_self, map_mul]
end Formalism.L2.Col
