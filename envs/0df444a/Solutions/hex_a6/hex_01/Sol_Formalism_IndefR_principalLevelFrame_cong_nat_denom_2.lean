-- Prove2me | solution 2 for Formalism.IndefR.principalLevelFrame.cong_nat_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:48:58.159796+00:00
-- url     : https://prove2.me/submissions/c04f0a6d-afe8-4023-920e-fc32d37c5bd0

import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_15.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNatCastEqOneTmul
import Theorems.hex_f9.hex_0d.Thm_Formalism_IndefR_principalLevelFrame_cong_natCast_eq_tmul_one
import Theorems.hex_80.hex_77.Thm_Formalism_IndefR_principalLevelFrame_cong_natCast_eq_one_tmul
import Theorems.hex_9c.hex_d3.Thm_Formalism_IndefR_principalLevelFrame_cong_adele_nat_denom
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
namespace Formalism.IndefR.principalLevelFrame
theorem _root_.solution (x : ReciprocityTheory.Aut.AL L) : ∃ d : ℕ, 0 < d ∧ (d : ReciprocityTheory.Aut.AL L) * x ∈ ReciprocityTheory.Aut.ALint L := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_pos, by rw [mul_zero]; exact Subring.zero_mem _⟩
  | tmul l a =>
    have halg : Algebra.IsAlgebraic ℤ L :=
      (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).2 inferInstance
    obtain ⟨m, hm0, hm⟩ := (halg.1 l).exists_integral_multiple
    obtain ⟨k, hk0, hk⟩ := cong_adele_nat_denom a
    refine ⟨m.natAbs * k, Nat.mul_pos (Int.natAbs_pos.2 hm0) hk0, ?_⟩
    have hint : IsIntegral ℤ ((m.natAbs : L) * l) := by
      have e : (m.natAbs : L) * l = ((m.sign : ℤ) : L) * (m • l) := by
        rw [zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Int.cast_natCast, Int.sign_mul_self_eq_natAbs]
      rw [e]
      exact IsIntegral.mul isIntegral_algebraMap hm
    have e2 : ((m.natAbs * k : ℕ) : ReciprocityTheory.Aut.AL L) * (l ⊗ₜ[L⁺] a) =
        (((m.natAbs : L) * l) ⊗ₜ[L⁺] (1 : ReciprocityTheory.Aut.AFplus L)) *
          ((1 : L) ⊗ₜ[L⁺] ((k : ReciprocityTheory.Aut.AFplus L) * a)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Nat.cast_mul, cong_natCast_eq_tmul_one m.natAbs,
        cong_natCast_eq_one_tmul k, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [e2]
    refine Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨⟨_, hint⟩, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨_, hk, rfl⟩))
  | add x y hx hy =>
    obtain ⟨dx, hx0, hx⟩ := hx
    obtain ⟨dy, hy0, hy⟩ := hy
    refine ⟨dx * dy, Nat.mul_pos hx0 hy0, ?_⟩
    have e : ((dx * dy : ℕ) : ReciprocityTheory.Aut.AL L) * (x + y) =
        (dy : ReciprocityTheory.Aut.AL L) * ((dx : ReciprocityTheory.Aut.AL L) * x) + (dx : ReciprocityTheory.Aut.AL L) * ((dy : ReciprocityTheory.Aut.AL L) * y) := by
      push_cast; ring
    rw [e]
    exact Subring.add_mem _ (Subring.mul_mem _ (natCast_mem _ _) hx) (Subring.mul_mem _ (natCast_mem _ _) hy)
end Formalism.IndefR.principalLevelFrame
