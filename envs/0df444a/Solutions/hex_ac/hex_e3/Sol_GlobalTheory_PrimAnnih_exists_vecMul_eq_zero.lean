-- Prove2me | solution 1 for GlobalTheory.PrimAnnih.exists_vecMul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:23:51.220587+00:00
-- url     : https://prove2.me/submissions/a9a1b3b1-652a-4304-a1fb-a2a52b553869

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.PrimAnnih
namespace GlobalTheory.PrimAnnih
theorem _root_.solution {W Ω ι κ : Type} [CommRing W] [IsDomain W] [Field Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : W →+* Ω) (hf : Function.Injective f)
    (A : Matrix ι κ W) (x : ι → Ω) (hx : x ≠ 0) (h : x ᵥ* A.map f = 0) :
    ∃ w : ι → W, w ≠ 0 ∧ w ᵥ* A = 0 := by
  classical
  by_contra H
  push_neg at H
  let L := FractionRing W
  let g : L →+* Ω := IsFractionRing.lift hf
  have hg : ∀ r, g (algebraMap W L r) = f r := fun r => IsFractionRing.lift_algebraMap hf r
  let AL : Matrix ι κ L := A.map (algebraMap W L)
  have hker : LinearMap.ker AL.vecMulLinear = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro l hl
    obtain ⟨⟨c, hc⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples (nonZeroDivisors W) Finset.univ l
    choose w hw using fun i => RingHom.mem_rangeS.1 (hint i (Finset.mem_univ i))
    have hl' : l ᵥ* AL = 0 := hl
    have h1 : w ᵥ* A = 0 := by
      funext j
      apply IsFractionRing.injective W L
      rw [RingHom.map_vecMul, Pi.zero_apply, map_zero]
      have e : (algebraMap W L ∘ w) = fun i => algebraMap W L c * l i := by
        funext i; simpa [Algebra.smul_def] using hw i
      rw [e]
      have := congrFun hl' j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this ⊢
      simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero, AL]
    have hw0 : w = 0 := by
      by_contra hw0; exact H w hw0 h1
    funext i
    have e1 := hw i
    rw [hw0, Pi.zero_apply, map_zero, Algebra.smul_def] at e1
    have hc0 : algebraMap W L c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
    exact (mul_eq_zero.1 e1.symm).resolve_left hc0
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective AL.vecMulLinear hker
  let P := LinearMap.toMatrix' G
  have hP : AL * P.transpose = 1 := by
    ext i j
    have := congrArg (fun φ => φ (Pi.single i 1) j) hG
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← LinearMap.toMatrix'_mulVec G] at this
    rw [Matrix.mul_apply, Matrix.one_apply,
      show (if i = j then (1:L) else 0) = (Pi.single i (1:L) : ι → L) j by simp [Pi.single_apply, eq_comm], ← this]
    simp [Matrix.mulVec, dotProduct, P, mul_comm, Matrix.vecMulLinear_apply]
  have hAf : AL.map g = A.map f := by ext i j; simp [AL, hg]
  have hP' : A.map f * (P.transpose.map g) = 1 := by
    rw [← hAf, ← Matrix.map_mul, hP, Matrix.map_one _ (map_zero g) (map_one g)]
  apply hx
  rw [← Matrix.vecMul_one x, ← hP', ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]
end GlobalTheory.PrimAnnih
