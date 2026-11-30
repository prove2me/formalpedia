-- Prove2me | solution 1 for HostParam.SlopeTestRemainingChoices.GaussRoot.exists_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:58:08.260667+00:00
-- url     : https://prove2.me/submissions/b0957abc-b0bb-4e07-b26e-930f71bf732a

import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_QuadraticCharacters_FieldOf
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicArithmetic_QuadraticCharacters_A0InfStabilizerTrivial
import Definitions.hex_e2.hex_5b.Def_Development_AutomorphicArithmetic_QuadraticCharacters_GaussRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
open HostParam
open HostParam.SlopeTestRemainingChoices HostParam.SlopeTestRemainingChoices.GaussRoot
namespace HostParam.SlopeTestRemainingChoices.GaussRoot
theorem _root_.solution {K : Type} [Field K] [CharZero K] {d : ℕ} [hd : Fact d.Prime]
    (hd4 : d % 4 = 3) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    ∃ G : K, G ^ 2 = -(d : K) ∧ ∀ (σ : K →+* K) (a : ℕ), a.Coprime d → σ ζ = ζ ^ a →
      σ G = ((quadraticChar (ZMod d) (a : ZMod d) : ℤ) : K) * G := by
  haveI : NeZero d := ⟨hd.out.ne_zero⟩
  have hζ1 : ζ ^ d = 1 := hζ.pow_eq_one
  let χ : MulChar (ZMod d) K := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom K)
  let ψ : AddChar (ZMod d) K := AddChar.zmodChar d hζ1
  have hchar : ringChar (ZMod d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hχ1 : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hχq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod d)).comp _
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root d hζ
  refine ⟨gaussSum χ ψ, ?_, ?_⟩
  · rw [gaussSum_sq hχ1 hχq hψ, ZMod.card]
    have hm : χ (-1) = -1 := by
      simp only [χ, MulChar.ringHomComp_apply, quadraticChar_neg_one hchar, ZMod.card,
        ZMod.χ₄_nat_three_mod_four hd4]
      simp
    rw [hm]
    ring
  · intro σ a ha hσ
    have hσψ : ∀ x : ZMod d, σ (ψ x) = ψ (a * x) := by
      intro x
      calc σ (ψ x) = σ (ζ ^ x.val) := rfl
        _ = ζ ^ (a * x.val) := by rw [map_pow, hσ, ← pow_mul]
        _ = ψ ((a * x.val : ℕ) : ZMod d) := (AddChar.zmodChar_apply' hζ1 _).symm
        _ = ψ (a * x) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
    let u : (ZMod d)ˣ := ZMod.unitOfCoprime a ha
    have hG : σ (gaussSum χ ψ) = gaussSum χ (ψ.mulShift u) := by
      simp only [gaussSum, map_sum, map_mul, AddChar.mulShift_apply]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hσψ]
      simp [χ, u]
    rw [hG, gaussSum_mulShift_eq, hχq.inv]
    simp [χ, u]
end HostParam.SlopeTestRemainingChoices.GaussRoot
