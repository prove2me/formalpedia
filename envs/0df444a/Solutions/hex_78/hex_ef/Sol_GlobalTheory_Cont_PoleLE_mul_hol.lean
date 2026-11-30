-- Prove2me | solution 1 for GlobalTheory.Cont.PoleLE.mul_hol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:02:06.682669+00:00
-- url     : https://prove2.me/submissions/81fd55f3-1b9a-4c88-a4d8-c66b4404beac

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_0f.hex_ad.Thm_GlobalTheory_Cont_IsExtAt_tendsto_of_poleLE
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
namespace PoleLE
theorem _root_.solution (a : PoleLE h s₀ k) (e : CoeffAt h s₀ (-k) c) (b : HolValueAt h' s₀ c') :
    PoleLE (fun s => h s * h' s) s₀ k ∧ CoeffAt (fun s => h s * h' s) s₀ (-k) (c * c') := by
  obtain ⟨H, ha, hk⟩ := id a
  obtain ⟨H', hb, hbn, rfl⟩ := b
  have t1 := ha.tendsto_of_poleLE a e
  have t2 : Tendsto H' (𝓝[≠] s₀) (𝓝 (H' s₀)) := hbn.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm := ha.mul hb
  have t3 : Tendsto (fun s => (s - s₀) ^ k * (H s * H' s)) (𝓝[≠] s₀) (𝓝 (c * H' s₀)) :=
    (t1.mul t2).congr fun s => by ring
  exact ⟨hm.poleLE_iff.mpr ⟨_, t3⟩, hm.coeffAt_of_tendsto t3⟩
end PoleLE
end GlobalTheory.Cont
