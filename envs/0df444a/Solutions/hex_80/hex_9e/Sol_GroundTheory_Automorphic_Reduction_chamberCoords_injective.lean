-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.chamberCoords_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:32:13.672863+00:00
-- url     : https://prove2.me/submissions/043db16d-c000-43d1-b0aa-effd450c6b30

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one


attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc

set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable (m : ℕ)
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution : Function.Injective (chamberCoords m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hd : ∀ l : Fin m, x l.castSucc = x l.succ := fun l => by
    have := congrFun hx l.castSucc
    rw [chamberCoords_castSucc] at this
    simpa [sub_eq_zero] using this
  have hconst : ∀ k : ℕ, ∀ hk : k < m + 1, x ⟨k, hk⟩ = x 0 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have h := hd ⟨k, by omega⟩
      have e1 : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
      have e2 : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, hk⟩ := rfl
      rw [e1, e2] at h
      rw [← h, ih]
  have hall : ∀ j, x j = x 0 := fun j => hconst j j.isLt
  have hs := congrFun hx (Fin.last m)
  rw [chamberCoords_last] at hs
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Pi.zero_apply] at hs
  have h0 : x 0 = 0 := by
    rcases mul_eq_zero.1 hs with h | h
    · exact absurd h (by positivity)
    · exact h
  funext j
  rw [hall, h0, Pi.zero_apply]
end GroundTheory.Automorphic.Reduction
