-- Prove2me | solution 1 for GlobalTheory.RedFun.IsFrames.exists_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:39.149268+00:00
-- url     : https://prove2.me/submissions/830def61-890c-489f-b64a-2065dbc0f810

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
import Theorems.hex_02.hex_bf.Thm_GlobalTheory_RedFun_frame_transport_semi
import Theorems.hex_c0.hex_3f.Thm_GlobalTheory_RedFun_frame_span_top
import Theorems.hex_61.hex_a0.Thm_GlobalTheory_RedFun_frame_map_span
import Theorems.hex_42.hex_cb.Thm_GlobalTheory_RedFun_Phi_Act
import Theorems.hex_0c.hex_68.Thm_GlobalTheory_RedFun_Act_smul
import Theorems.hex_25.hex_d8.Thm_GlobalTheory_RedFun_Phi_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
variable {k G : Type} [Field k] [Group G] {Rk : Type} [CommRing Rk] [Algebra k Rk] {l n : ℕ} [NeZero n]
  {R : RingPG k l} {κ : k⸨X⸩ →+* Rk} {φ : Rk →ₐ[k] Rk} {a : G → (Rk →ₐ[k] Rk)} {g₀ : G} {ε : ZMod n → Rk}
  {Obj : Ob k G → Prop} {β : ∀ A : Ob k G, ZMod n → (Vc k A.m →+ Rk ⊗[k] (Fin A.m → k))}
namespace GlobalTheory.RedFun
namespace IsFrames
theorem _root_.solution (H : IsFrames R κ φ a g₀ ε Obj β) (A : Ob k G) (hA : Obj A) :
    ∃ D : ModPG R n (Vc k A.m), (∀ i x, β A i (D.φ i x) = Phi φ A.m (β A (i - 1) x)) ∧
      ∀ i x, β A i (D.γ i x) = Act a A g₀ (β A i x) := by
  choose p hp hps using fun i => frame_transport_semi (H.frame A hA (i - 1)) (H.frame A hA i) (Phi φ A.m) R.φ
    (fun c y => by rw [Phi_smul, H.κ_φ]) (H.st_φ A hA i)
  choose g hg hgs using fun i => frame_transport_semi (H.frame A hA i) (H.frame A hA i) (Act a A g₀) R.γ
    (fun c y => by rw [Act_smul, H.κ_γ]) (H.st_γ A hA i)
  refine ⟨{ φ := p, γ := g, φ_semi := hps, γ_semi := hgs, etale := fun i => ?_, γ_bij := fun i => ⟨?_, ?_⟩,
            comm := fun i x => (H.frame A hA i).1 ?_ }, hp, hg⟩
  · refine frame_span_top (H.ε_idem i) (H.ε_ne i) (H.frame A hA i) _ fun t => ?_
    have := frame_map_span (β A (i - 1)) (β A i) (Phi φ A.m).toAddMonoidHom φ (Phi_smul φ A.m) (p i) (hp i)
      ((H.frame A hA (i - 1)).2.2.2 t)
    rw [← H.ε_φ i]
    exact this
  · intro x y e
    refine (H.frame A hA i).1 (H.γ_inj A ?_)
    rw [← hg, ← hg, e]
  · intro y
    obtain ⟨x, hx⟩ := H.γ_surj A hA i y
    exact ⟨x, (H.frame A hA i).1 (by rw [hg, hx])⟩
  · rw [hp, hg, hg, hp, Phi_Act H.comm]
end IsFrames
end GlobalTheory.RedFun
