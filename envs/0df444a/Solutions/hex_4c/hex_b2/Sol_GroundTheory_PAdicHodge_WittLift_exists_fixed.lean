-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.exists_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:42.703215+00:00
-- url     : https://prove2.me/submissions/25fa30b9-f8b7-415c-8612-aff305bcce13

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Theorems.hex_51.hex_2f.Thm_GroundTheory_PAdicHodge_WittLift_matOp_p_smul
import Theorems.hex_c7.hex_55.Thm_GroundTheory_PAdicHodge_WittLift_resOp_smul
import Theorems.hex_f1.hex_4f.Thm_GroundTheory_PAdicHodge_WittLift_red_matOp
import Theorems.hex_34.hex_e9.Thm_GroundTheory_PAdicHodge_WittLift_red_iterate_matOp
import Theorems.hex_36.hex_a6.Thm_GroundTheory_PAdicHodge_WittLift_red_sub
import Theorems.hex_e0.hex_74.Thm_GroundTheory_PAdicHodge_WittLift_red_p_smul
import Theorems.hex_3e.hex_20.Thm_GroundTheory_PAdicHodge_WittLift_exists_eq_p_smul_of_red
import Theorems.hex_10.hex_c4.Thm_GroundTheory_PAdicHodge_WittLift_exists_lift
import Theorems.hex_18.hex_d8.Thm_GroundTheory_PAdicHodge_WittLift_matOp_sub_surjective
import Theorems.hex_fb.hex_91.Thm_GroundTheory_PAdicHodge_SemilinearResidue_exists_fixed_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [Field k] [IsAlgClosed k] [CharP k p] {ι : Type*} [Fintype ι] {e : ℕ}
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution (he : 0 < e) (A : Matrix ι ι (𝕎 k)) {τ : 𝕎 k →+* 𝕎 k}
    (hτ : ∀ y, (τ y).coeff 0 = y.coeff 0 ^ p ^ e) (x₀ : ι → 𝕎 k)
    (hx₀ : ∀ N, red ((⇑(matOp A τ))^[N] x₀) ≠ 0) :
    ∃ y, matOp A τ y = y ∧ red y ≠ 0 := by
  obtain ⟨yb, hyb0, hyb⟩ := SemilinearResidue.exists_fixed_ne_zero (p := p) he (resOp_smul (p := p) (e := e) A) (red x₀)
    (fun N => by rw [← red_iterate_matOp A hτ]; exact hx₀ N)
  obtain ⟨y₀, rfl⟩ := exists_lift (p := p) yb
  obtain ⟨w, hw⟩ := exists_eq_p_smul_of_red (matOp A τ y₀ - y₀) (by
    rw [red_sub, red_matOp A hτ, hyb, sub_self])
  obtain ⟨x, hx⟩ := matOp_sub_surjective he A hτ w
  refine ⟨y₀ - (p : 𝕎 k) • x, ?_, ?_⟩
  · rw [map_sub, matOp_p_smul, sub_eq_sub_iff_sub_eq_sub, hw, ← smul_sub, hx]
  · rw [red_sub, red_p_smul, sub_zero]
    exact hyb0
end GroundTheory.PAdicHodge.WittLift
