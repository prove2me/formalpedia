-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.val_tw_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:20:22.903607+00:00
-- url     : https://prove2.me/submissions/a826d9d3-4cc1-494f-89e9-46ae2656d2eb

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
import Theorems.hex_59.hex_ff.Thm_Formalism_MainNotions_G_CmpJ_nrm_val_M
import Theorems.hex_9d.hex_33.Thm_P2M_Formalism_MainNotions_G_CmpJ_nrm_val_M__61aca727328d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Tau : Type} [Fintype Tau] {n : ℕ}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (hn : 0 < n) (k a : ℂ) (hk : k ≠ 0) (ha : a ≠ 0) (G : Tau → Matrix (Fin n) (Fin n) ℂ) (lam : Tau → DomWeight n) (c : ℤ)
    (M : Tau → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ τ, IsUnit (M τ).det) (Q : MvPolynomial (Tau × Fin n × Fin n) ℂ) (z : Frames G) (v : ℂ) :
    v = fnOf G (shiftOf (fun τ => shW (lam τ) c)) M Q z ↔
      k * (a * detF c z * v) = fnOf G (shiftOf lam) M ((k * a * ∏ τ, (M τ).det ^ (-c)) • Q) z := by
  have h1 : fnOf G (shiftOf lam) M ((k * a * ∏ τ, (M τ).det ^ (-c)) • Q) z =
      k * (a * ((∏ τ, (M τ).det ^ (-c)) * fnOf G (shiftOf lam) M Q z)) := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  constructor
  · intro hv
    rw [nrm_val_M hn a G lam c M hM Q z v hv]
  · intro hv
    exact nrm_val_M' hn a ha G lam c M hM Q z v (mul_left_cancel₀ hk hv)
end Formalism.MainNotions.G.CmpJ
