-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.FundGen.ringHom_eq_frob_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:04:12.940008+00:00
-- url     : https://prove2.me/submissions/d6cab216-10e1-4592-89e2-48090f90d9cc

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.FundGen
namespace GlobalTheory.CompanionTheory.Ar.GR.FundGen
theorem _root_.solution (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [CharP F p]
    (f : ℕ) (hc : Fintype.card F = p ^ f) (α : F →+* F) :
    ∃ n < f, ∀ a, α a = a ^ p ^ n := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hcomm : ∀ r : ZMod p, α (algebraMap (ZMod p) F r) = algebraMap (ZMod p) F r := fun r =>
    DFunLike.congr_fun
      (Subsingleton.elim (α.comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) F)) r
  let β : F →ₐ[ZMod p] F := { α with commutes' := hcomm }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) F).2 β
  have hrank : Module.finrank (ZMod p) F = f := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card, hc] at h1
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm
  have key : ∀ k : ℕ, ∀ x : F, (FiniteField.frobeniusAlgHom (ZMod p) F ^ k) x = x ^ p ^ k := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ (FiniteField.frobeniusAlgHom (ZMod p) F) k, AlgHom.mul_apply, ih,
        FiniteField.frobeniusAlgHom_apply, ZMod.card, ← pow_mul, pow_succ' p k]
  refine ⟨(n : ℕ), lt_of_lt_of_eq n.isLt hrank, fun a => ?_⟩
  have h2 : (FiniteField.frobeniusAlgHom (ZMod p) F ^ (n : ℕ)) a = β a := DFunLike.congr_fun hn a
  rw [key] at h2
  exact h2.symm
end GlobalTheory.CompanionTheory.Ar.GR.FundGen
