-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.kernel_target_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:21:33.972121+00:00
-- url     : https://prove2.me/submissions/f3d2a80f-d1e3-460e-91e0-e1c16b0bb70e

import Definitions.hex_dc.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LatAtZeroUpd
import Definitions.hex_a5.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates
import Theorems.hex_d4.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_prod_zpow_upd
import Theorems.hex_ef.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Traw_mul
import Theorems.hex_da.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vB_vJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hp : (p : X.G.Kf) ≠ 0) (a a' : X.G.Kf) (ha' : a' ≠ 0) (v : X.Pl) (j : ℕ) (La : X.Lt j)
    (c' : X.Lv.comp (j + 1)) (L' : (X.Pj (j + 1)).Tup) (i : ℕ)
    (L1 : Submodule ((X.Pj (j + 1)).W (X.vJ (j + 1) v)) (Fin ((X.Pj (j + 1)).m + 1) → (X.Pj (j + 1)).Qq (X.vJ (j + 1) v)))
    (hE : IsEdge p ((X.Pj (j + 1)).n' (X.vJ (j + 1) v)) i ⟨L1, L' (X.vJ (j + 1) v)⟩)
    (f : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v) → ℚ) (G : (X.Pj j).Xsp) :
    T0 Y a a' v j La (c', Function.update L' (X.vJ (j + 1) v) L1) f G =
      cA X a' v j i • T0 Y a a' v j La (c', L') f G := by
  have e1 : Y.len v (j + 1) (Function.update L' (X.vJ (j + 1) v) L1) = Y.len v (j + 1) L' - i := by
    have := Y.len_edge (j + 1) (X.vJ (j + 1) v) i L' L1 hE
    rwa [vB_vJ] at this
  have e2 : ∀ u, u ≠ v → Y.len u (j + 1) (Function.update L' (X.vJ (j + 1) v) L1) = Y.len u (j + 1) L' := by
    intro u hu
    exact Y.len_other (j + 1) (X.vJ (j + 1) v) u L' L1 (by rw [vB_vJ]; exact hu)
  have e3 : Y.eT j (c', Function.update L' (X.vJ (j + 1) v) L1) =
      Y.eT j (c', L') * (p : X.G.Kf) ^ (-(X.vm v (j + 1) * i)) := by
    unfold Pend.eT
    apply prod_zpow_upd _ hp _ _ v
    · show X.vm v (j + 1) * Y.len v (j + 1) (Function.update L' (X.vJ (j + 1) v) L1) = _
      rw [e1]; ring
    · intro u hu
      show X.vm u (j + 1) * Y.len u (j + 1) (Function.update L' (X.vJ (j + 1) v) L1) = _
      rw [e2 u hu]
  have e4 : Y.volE v j La.2 (Function.update L' (X.vJ (j + 1) v) L1) =
      Y.volE v j La.2 L' - (NN X.G.P.m X.t j : ℤ) * i := by
    unfold Pend.volE
    rw [e1]; ring
  have e5 := Y.aw_tgt v j La (c', L') L1
  unfold T0
  show Traw Y j (Y.eS j La * (Y.eT j (c', Function.update L' (X.vJ (j + 1) v) L1))⁻¹)
    (a ^ (Y.len v j La.2) * a' ^ (Y.len v (j + 1) (Function.update L' (X.vJ (j + 1) v) L1)) *
      (p : X.G.Kf) ^ (-(hv X v * Y.volE v j La.2 (Function.update L' (X.vJ (j + 1) v) L1))))
    (Y.Xi v j (Y.aw v j La (c', Function.update L' (X.vJ (j + 1) v) L1)) f) G = _
  rw [e5, e3, e1, e4]
  have s1 : Y.eS j La * (Y.eT j (c', L') * (p : X.G.Kf) ^ (-(X.vm v (j + 1) * i)))⁻¹ =
      (Y.eS j La * (Y.eT j (c', L'))⁻¹) * (p : X.G.Kf) ^ (X.vm v (j + 1) * i) := by
    rw [mul_inv, ← zpow_neg, neg_neg, mul_assoc]
  have s2 : a ^ (Y.len v j La.2) * a' ^ (Y.len v (j + 1) L' - i) *
      (p : X.G.Kf) ^ (-(hv X v * (Y.volE v j La.2 L' - (NN X.G.P.m X.t j : ℤ) * i))) =
      (a ^ (Y.len v j La.2) * a' ^ (Y.len v (j + 1) L') * (p : X.G.Kf) ^ (-(hv X v * Y.volE v j La.2 L'))) *
        (a' ^ (-(i : ℤ)) * (p : X.G.Kf) ^ (hv X v * (NN X.G.P.m X.t j : ℤ) * i)) := by
    rw [sub_eq_add_neg, zpow_add₀ ha',
      show -(hv X v * (Y.volE v j La.2 L' - (NN X.G.P.m X.t j : ℤ) * i)) =
        -(hv X v * Y.volE v j La.2 L') + hv X v * (NN X.G.P.m X.t j : ℤ) * i by ring, zpow_add₀ hp]
    ring
  rw [s1, s2, Traw_mul]
  rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
