-- Prove2me | solution 1 for Formalism.L2.G.Pend.delF_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:07.04915+00:00
-- url     : https://prove2.me/submissions/c63b73e3-6a91-48d9-a8fd-e54095a6f375

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_38.hex_1a.Thm_Formalism_L2_G_Pend_pairD_SA
import Theorems.hex_2b.hex_d5.Thm_Formalism_L2_G_Pend_lamB_comp
import Theorems.hex_96.hex_89.Thm_Formalism_L2_G_Pend_tau_numD
import Theorems.hex_a1.hex_d6.Thm_Formalism_L2_G_Pend_tau_denD
import Theorems.hex_ec.hex_a1.Thm_Formalism_L2_G_Pend_normalizing_constant_ne_zero
import Theorems.hex_c1.hex_9f.Thm_Formalism_L2_G_Pend_pairD_cD_mul
import Theorems.hex_ef.hex_8e.Thm_Formalism_L2_G_Pend_delF_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution (G G' : (X.Pj j).Xsp) (c0 : Kc)
    (hS : subD X Kc j G' = cD X Kc j c0 * lamB X Kc j (fun v => (B v)⁻¹) (subD X Kc j G))
    (hG : GoodG X Kc j G) (f : MvPowerSeries (X.ZA j) Kc) :
    GoodG X Kc j G' ∧ delF X Kc j G' (SA X Kc j B f) =
      (c0 * d1 X Kc j B * (n1 X Kc j B)⁻¹) • delF X Kc j G f := by
  obtain ⟨R, hR⟩ := hG
  have h1 := congrArg (lamB X Kc j fun v => (B v)⁻¹) hR
  rw [map_mul, map_mul, tau_numD, tau_denD] at h1
  have hn : cD X Kc j (n1 X Kc j B)⁻¹ * cD X Kc j (n1 X Kc j B) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (normalizing_constant_ne_zero X Kc j B), map_one]
  have h2 : subD X Kc j G' * numD X Kc j = denD X Kc j *
      (cD X Kc j (c0 * d1 X Kc j B * (n1 X Kc j B)⁻¹) * lamB X Kc j (fun v => (B v)⁻¹) R) := by
    rw [hS]
    calc cD X Kc j c0 * lamB X Kc j (fun v => (B v)⁻¹) (subD X Kc j G) * numD X Kc j
        = (cD X Kc j (n1 X Kc j B)⁻¹ * cD X Kc j (n1 X Kc j B)) *
            (cD X Kc j c0 * lamB X Kc j (fun v => (B v)⁻¹) (subD X Kc j G) * numD X Kc j) := by rw [hn, one_mul]
      _ = cD X Kc j (n1 X Kc j B)⁻¹ * cD X Kc j c0 *
            (lamB X Kc j (fun v => (B v)⁻¹) (subD X Kc j G) * (cD X Kc j (n1 X Kc j B) * numD X Kc j)) := by ring
      _ = _ := by
          rw [h1, map_mul, map_mul]
          ring
  refine ⟨⟨_, h2⟩, ?_⟩
  rw [delF_eq X Kc j G' _ h2, pairD_cD_mul, pairD_SA, lamB_comp, delF_eq X Kc j G R hR]
end Formalism.L2.G.Pend
