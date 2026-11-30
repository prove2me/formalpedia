-- Prove2me | solution 1 for GlobalTheory.K5.TraceTower.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:56.838505+00:00
-- url     : https://prove2.me/submissions/5609c84b-3985-43f6-92f5-18d2f590020f

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Theorems.hex_8b.hex_50.Thm_GlobalTheory_K5_TraceTower_qq_pow_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TraceTower
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
open Polynomial
namespace GlobalTheory.K5.TraceTower
theorem _root_.solution (T : Tower p Ω) (n : ℕ) (a b : ℕ) (ha : ¬ p ∣ a) :
    ∃ f : On p n →ₐ[O0 p] Ω, f (xn p n) = T.ζ n ^ a ∧ f (yn p n) = T.ζ n ^ b * T.qq n := by
  classical
  have hp := (Fact.out : p.Prime)
  have hcop : a.Coprime (p ^ n) :=
    Nat.Coprime.pow_right n (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ha))
  have hprim : IsPrimitiveRoot (T.ζ n ^ a) (p ^ n) := (T.prim n).pow_of_coprime a hcop
  let φ : Polynomial (Polynomial (O0 p)) →ₐ[O0 p] Ω :=
    aevalTower (aeval (T.ζ n ^ a)) (T.ζ n ^ b * T.qq n)
  have hle : towerIdeal p n ≤ RingHom.ker φ := by
    refine Ideal.span_le.2 ?_
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      show aevalTower (aeval (T.ζ n ^ a)) (T.ζ n ^ b * T.qq n) (C (cyclotomic (p ^ n) (O0 p))) = 0
      rw [aevalTower_C, aeval_def, ← eval_map, map_cyclotomic]
      exact hprim.isRoot_cyclotomic (pow_pos hp.pos n)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      show aevalTower (aeval (T.ζ n ^ a)) (T.ζ n ^ b * T.qq n) (X ^ (p ^ n) - C (C (qO p))) = 0
      rw [map_sub, map_pow, aevalTower_X, aevalTower_C, aeval_C, mul_pow, qq_pow_top, ← pow_mul,
        mul_comm b, pow_mul, (T.prim n).pow_eq_one, one_pow, one_mul, sub_self]
  let f0 : On p n →ₐ[O0 p] Ω := Ideal.Quotient.liftₐ (towerIdeal p n) φ (fun x hx => (RingHom.mem_ker).1 (hle hx))
  have hf0x : f0 (xn p n) = T.ζ n ^ a := by
    show aevalTower (aeval (T.ζ n ^ a)) (T.ζ n ^ b * T.qq n) (C X) = _
    rw [aevalTower_C, aeval_X]
  have hf0y : f0 (yn p n) = T.ζ n ^ b * T.qq n := by
    show aevalTower (aeval (T.ζ n ^ a)) (T.ζ n ^ b * T.qq n) X = _
    rw [aevalTower_X]
  exact ⟨f0, hf0x, hf0y⟩
end GlobalTheory.K5.TraceTower
