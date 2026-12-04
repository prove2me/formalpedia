-- Prove2me | solution 1 for GlobalTheory.AnPer.ClosedSq.diff1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:37:20.318635+00:00
-- url     : https://prove2.me/submissions/35b324e0-ec57-4b7f-b59c-7921dbb40f17

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_8e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetExtensionSquareZero
import Definitions.hex_07.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhd
import Definitions.hex_54.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormDegZeroCocycleClosed
import Theorems.hex_85.hex_ff.Thm_GlobalTheory_AnPer_ClosedSq_diff
import Theorems.hex_52.hex_de.Thm_GlobalTheory_AnPer_ClosedSq_sum_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.ClosedSq
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F)
namespace GlobalTheory.AnPer.ClosedSq
theorem _root_.solution (h : C1 K.Oc) (hh : ∀ (T T' T'' : K.Obj) (φ : T ⟶ T') (ψ : T' ⟶ T''), φ.deg = 0 → ψ.deg = 0 →
      h T T'' (φ ≫ ψ) = ψ.φ (h T T' φ) + h T' T'' ψ) (k : K.K)
    (θ : TrivSqZeroExt (Hol (K.W k)) (Fin g → Hol (K.W k))) (hθ : θ = h _ _ (jet0 k) - h _ _ (jet1 k)) (h0 : θ.fst = 0)
    {T : K.Obj} (f₁ f₂ : K.triv k ⟶ T) (a : Fin g) (e : T.C) (d₁ : f₁.deg = 0) (d₂ : f₂.deg = 0)
    (he : e ∈ T.J) (hee : e * e = 0)
    (hf : ∀ x : Hol (K.W k), f₂.φ x = f₁.φ x + f₁.φ (dw a x : Hol (K.W k)) * e) (u₁ u₂ : T.C)
    (h₁ : u₁ = h _ _ f₁) (h₂ : u₂ = h _ _ f₂) :
    u₁ - u₂ = f₁.φ (θ.snd a : Hol (K.W k)) * e := by
  have := diff K h hh k θ hθ f₁ f₂ (Pi.single a e) d₁ d₂
    (fun c ↦ by rw [Pi.single_apply]; split_ifs; exacts [he, T.J.zero_mem])
    (fun c d ↦ by
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs
      exacts [hee, mul_zero _, zero_mul _, mul_zero _])
    (fun x ↦ (hf x).trans (congrArg (f₁.φ x + ·) (sum_single (fun c ↦ f₁.φ (dw c x : Hol (K.W k))) a e).symm)) u₁ u₂ h₁ h₂
  rw [this, h0, sum_single (fun c ↦ f₁.φ (θ.snd c : Hol (K.W k)))]
  exact (congrArg (· + _) (map_zero f₁.φ)).trans (zero_add _)
end GlobalTheory.AnPer.ClosedSq
