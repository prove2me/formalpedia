-- Prove2me | solution 1 for GlobalTheory.AdeleDenominators.column_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:28:45.057496+00:00
-- url     : https://prove2.me/submissions/8f2092c3-7e0b-4118-ac79-8f3d7fbfa355

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.AdeleDenominators
namespace GlobalTheory.AdeleDenominators
theorem _root_.solution {F E R W n κ : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R]
    [AddCommGroup W] [Module E W] [Fintype n] [DecidableEq n] [Fintype κ] (b : Module.Basis κ F E)
    (f : Module.Basis n E W) (M : Matrix n n (R ⊗[F] E)) (i : n) (B N : ℕ) :
    M.mulVec (fun l => (1 : R) ⊗ₜ[F] (Pi.single i ((B * N : ℕ) : E) : n → E) l) =
      ∑ j, ∑ k, fun l => ((N : R) * (Algebra.TensorProduct.basis R b).repr (M j i) k) ⊗ₜ[F]
        f.repr (((B : E) * b k) • f j) l := by
  have hv : (fun l => (1 : R) ⊗ₜ[F] (Pi.single i ((B * N : ℕ) : E) : n → E) l) =
      Pi.single i ((B * N : ℕ) : R ⊗[F] E) := by
    funext l
    by_cases hl : l = i
    · subst hl
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact map_natCast (Algebra.TensorProduct.includeRight : E →ₐ[F] R ⊗[F] E) _
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, TensorProduct.tmul_zero]
  have e1 : ((B * N : ℕ) : R ⊗[F] E) = (N : R) ⊗ₜ[F] (B : E) := by
    have a1 : ((B : ℕ) : R ⊗[F] E) = (1 : R) ⊗ₜ[F] (B : E) :=
      (map_natCast (Algebra.TensorProduct.includeRight : E →ₐ[F] R ⊗[F] E) _).symm
    rw [Nat.cast_mul, a1, Algebra.TensorProduct.natCast_def N, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  rw [hv, Matrix.mulVec_single]
  funext l
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · rw [Finset.sum_apply]
    have hy2 := (Algebra.TensorProduct.basis R b).sum_repr (M l i)
    change M l i * _ = _
    conv_lhs => rw [← hy2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MulOpposite.unop_op, e1, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul',
      Algebra.TensorProduct.tmul_mul_tmul,
      smul_eq_mul, mul_one, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, mul_comm (b k), mul_comm _ (N : R)]
  · intro j _ hj
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hj.symm, smul_zero,
      TensorProduct.tmul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h
end GlobalTheory.AdeleDenominators
