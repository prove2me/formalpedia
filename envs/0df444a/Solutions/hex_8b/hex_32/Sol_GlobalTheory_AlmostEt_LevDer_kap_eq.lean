-- Prove2me | solution 1 for GlobalTheory.AlmostEt.LevDer.kap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:29.112049+00:00
-- url     : https://prove2.me/submissions/8239d521-480d-42e3-ad44-7ac633f4529e

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt.LevDer
theorem _root_.solution (T : Tower p Ω) (n : ℕ) (ι : On p n →ₐ[O0 p] Ω) (hι : IsEmb T n ι) (a : On p n) :
    (kap T n a : Ω) = ι a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : ∀ c, ι (Ideal.Quotient.mk (towerIdeal p n) (C (C c))) = algebraMap (O0 p) Ω c :=
    fun c => ι.commutes c
  have h2 : ι (Ideal.Quotient.mk (towerIdeal p n) (C X)) = T.ζ n := hι.1
  have h3 : ι (Ideal.Quotient.mk (towerIdeal p n) X) = T.qq n := hι.2
  have : ((integralClosure (O0 p) Ω).val.toRingHom.comp (ev T n)) =
      (ι.toRingHom.comp (Ideal.Quotient.mk (towerIdeal p n))) := by
    apply Polynomial.ringHom_ext
    · intro g
      induction g using Polynomial.induction_on' with
      | add g h hg hh => rw [C_add, map_add, map_add, hg, hh]
      | monomial k c =>
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        simp only [RingHom.coe_comp, Function.comp_apply, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, h1, h2]
        simp only [ev, ev2, coe_eval₂RingHom, eval₂_C, eval₂_X, Subalgebra.coe_val, AlgHom.coe_toRingHom]
        rfl
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h3]
      simp only [ev, ev2, coe_eval₂RingHom, eval₂_X, Subalgebra.coe_val, AlgHom.coe_toRingHom]
      rfl
  exact congrArg (fun φ => φ f) this
end GlobalTheory.AlmostEt.LevDer
