-- Prove2me | solution 1 for Formalism.L2.Col.vdil_eq_put
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:39:06.214701+00:00
-- url     : https://prove2.me/submissions/a3483aab-9265-4927-9638-185c6ad1478b

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_b0.hex_3e.Thm_Formalism_L2_Col_rll_put_ne
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self
import Theorems.hex_c1.hex_a3.Thm_Formalism_UG_P_afsplit_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h : ∀ v', v' ≠ v → bc (prV (E := E) v') x = 1) : x = rll_put n v (bc (prV (E := E) v) x) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [← sub_eq_zero]
  apply afsplit_inj
  intro w
  rw [map_sub, sub_eq_zero]
  have e : bc (prV (E := E) w) x = bc (prV (E := E) w) (rll_put n v (bc (prV (E := E) v) x)) := by
    by_cases hw : w = v
    · subst hw; rw [rll_put_self]
    · rw [h w hw, rll_put_ne n v w hw]
  exact congrArg (fun g : GL (Fin n) (E ⊗[F] w.adicCompletion F) =>
    (g : Matrix (Fin n) (Fin n) (E ⊗[F] w.adicCompletion F)) i j) e
end Formalism.L2.Col
