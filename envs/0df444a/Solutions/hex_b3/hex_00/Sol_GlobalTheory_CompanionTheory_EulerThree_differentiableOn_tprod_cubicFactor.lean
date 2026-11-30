-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.differentiableOn_tprod_cubicFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:08:18.952189+00:00
-- url     : https://prove2.me/submissions/746d8dd0-2509-412b-b3b3-05553dad0a06

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Theorems.hex_3b.hex_40.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_cubicFactor_sub_one_le
import Theorems.hex_65.hex_a5.Thm_GlobalTheory_CompanionTheory_EulerThree_differentiableAt_cubicFactor
import Theorems.hex_f5.hex_3d.Thm_GlobalTheory_CompanionTheory_EulerThree_summable_rpow_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
variable {ι : Type*} {p : ι → ℕ} {a b c : ι → ℂ}
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution (hinj : Function.Injective p) (hp : ∀ i, 2 ≤ p i)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1) :
    DifferentiableOn ℂ (fun s => ∏' i, cubicFactor (p i) (a i) (b i) (c i) s)
      {s : ℂ | 1 < s.re} := by
  intro s hs
  have hs : 1 < s.re := hs
  obtain ⟨σ₀, h1, h2⟩ : ∃ σ₀ : ℝ, 1 < σ₀ ∧ σ₀ < s.re := exists_between hs
  let K : Set ℂ := {z | σ₀ < z.re}
  have hK : IsOpen K := isOpen_lt continuous_const Complex.continuous_re
  have hKd : ∀ i, DifferentiableOn ℂ (fun z => cubicFactor (p i) (a i) (b i) (c i) z) K :=
    fun i z hz => (differentiableAt_cubicFactor (hp i) (ha i) (hb i) (hc i)
      (by have : σ₀ < z.re := hz
          linarith)).differentiableWithinAt
  have hprod := ((summable_rpow_neg hinj h1).mul_left 14).hasProdLocallyUniformlyOn_one_add
    (f := fun i z => cubicFactor (p i) (a i) (b i) (c i) z - 1) hK
    (.of_forall fun i z hz => by
      have hz' : σ₀ < z.re := hz
      refine (norm_cubicFactor_sub_one_le (hp i) (ha i) (hb i) (hc i)
        (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have : (2 : ℝ) ≤ p i := by exact_mod_cast hp i
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (fun i => ((hKd i).sub (differentiableOn_const _)).continuousOn)
  have hd : DifferentiableOn ℂ
      (fun z => ∏' i, (1 + (cubicFactor (p i) (a i) (b i) (c i) z - 1))) K :=
    hprod.differentiableOn (.of_forall fun _ => by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ => hKd i)) hK
  have h3 := hd.differentiableAt (hK.mem_nhds h2)
  simp only [add_sub_cancel] at h3
  exact h3.differentiableWithinAt
end GlobalTheory.CompanionTheory.EulerThree
