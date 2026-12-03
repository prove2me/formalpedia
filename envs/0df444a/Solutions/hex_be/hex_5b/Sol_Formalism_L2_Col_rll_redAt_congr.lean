-- Prove2me | solution 1 for Formalism.L2.Col.rll_redAt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:24:50.160431+00:00
-- url     : https://prove2.me/submissions/5e5cbb54-e6e8-461b-bc9d-d0e46811b4ea

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_37.hex_f6.Thm_Formalism_L2_DIV_reduction_local
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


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
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution {P : Pl E} {v : HeightOneSpectrum (𝓞 F)} (hv : IsOver v P)
    (x y : St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)))
    (h : bc (prV (E := E) v) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = bc (prV (E := E) v) y) :
    redAt 1 P x = redAt 1 P y := by
  have h1 : bc (prV (E := E) v) ((x * y⁻¹ : St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) :
      GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h, mul_inv_cancel]
  have h2 := Formalism.L2.DIV.reduction_local F E n 1 P v hv _ (x * y⁻¹).2 h1
  rw [redFn, Formalism.L2.DIV.extendOne_of_mem _ (x * y⁻¹).2] at h2
  have h3 : redAt 1 P (x * y⁻¹) = 1 := h2
  rw [map_mul, map_inv, mul_inv_eq_one] at h3
  exact h3
end Formalism.L2.Col
