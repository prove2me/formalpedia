-- Prove2me | solution 1 for GlobalTheory.UCls.NormOne.exists_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:00:12.249569+00:00
-- url     : https://prove2.me/submissions/59d610b0-9948-4cf1-be96-72d6b20d9c4c

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_UCls_NormOne_one_tmul_natCast
import Theorems.hex_c4.hex_e5.Thm_GlobalTheory_UCls_NormOne_one_tmul_mul
import Theorems.hex_dd.hex_85.Thm_GlobalTheory_UCls_NormOne_exists_nat_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_0b.Thm_GlobalTheory_AdIdem_exists_eq_one_tmul_add
import Theorems.hex_98.hex_67.Thm_GlobalTheory_AdIdem_mem_range_of_one_tmul_mem
import Theorems.hex_2d.hex_cc.Thm_GlobalTheory_AdIdem_mul_mem_hat
import Theorems.hex_bd.hex_cf.Thm_GlobalTheory_AdLat_one_tmul_mem_adelicCompletionOfElementSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.NormOne
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UCls.NormOne
theorem _root_.solution (z w : RA F E) (hzw : z * w = 1)
    (hz : z ∈ hat1 F (Set.range (algebraMap (𝓞 E) E))) :
    ∃ I : (Ideal (𝓞 E))⁰, (∀ x ∈ (I : Ideal (𝓞 E)), w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) ∈
        hat1 F (Set.range (algebraMap (𝓞 E) E))) ∧
      ∃ x ∈ (I : Ideal (𝓞 E)), ∃ e ∈ (I : Ideal (𝓞 E)), ∃ h ∈ hat1 F (Set.range (algebraMap (𝓞 E) E)),
        z = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) +
          (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (e : E) * h := by
  let I : Ideal (𝓞 E) :=
    { carrier := {x | w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) ∈
        hat1 F (Set.range (algebraMap (𝓞 E) E))}
      add_mem' := by
        intro x y hx hy
        change w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] ((x : E) + (y : E)) ∈
          hat1 F (Set.range (algebraMap (𝓞 E) E))
        rw [TensorProduct.tmul_add, mul_add]
        exact add_mem hx hy
      zero_mem' := by
        change w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (0 : E) ∈
          hat1 F (Set.range (algebraMap (𝓞 E) E))
        rw [TensorProduct.tmul_zero, mul_zero]
        exact zero_mem _
      smul_mem' := by
        intro a x hx
        change w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] ((a : E) * (x : E)) ∈
          hat1 F (Set.range (algebraMap (𝓞 E) E))
        rw [one_tmul_mul, mul_left_comm]
        exact GlobalTheory.AdIdem.mul_mem_hat F E (one_tmul_mem_adelicCompletionOfElementSet F ⟨a, rfl⟩) hx }
  obtain ⟨e, he, hew⟩ := exists_nat_mul_mem w
  have he' : (e : E) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have heE : (((e : 𝓞 E)) : E) = e := map_natCast (algebraMap (𝓞 E) E) e
  have heI : (e : 𝓞 E) ∈ I := by
    change w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (((e : 𝓞 E)) : E) ∈
          hat1 F (Set.range (algebraMap (𝓞 E) E))
    rw [heE, one_tmul_natCast, mul_comm]
    exact hew
  have hI : I ∈ (Ideal (𝓞 E))⁰ := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    rw [h0] at heI
    exact (Nat.cast_ne_zero.2 he.ne') (Ideal.mem_bot.1 heI)
  obtain ⟨y, h, hh, hy⟩ := GlobalTheory.AdIdem.exists_eq_one_tmul_add F E
    ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (e : E)⁻¹ * z)
  have hz' : z = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] ((e : E) * y) + (e : RA F E) * h := by
    rw [one_tmul_mul, one_tmul_natCast, ← mul_add, ← hy, ← one_tmul_natCast, ← mul_assoc,
      ← one_tmul_mul, mul_inv_cancel₀ he', ← Algebra.TensorProduct.one_def, one_mul]
  have hint : (e : E) * y ∈ Set.range (algebraMap (𝓞 E) E) := by
    apply GlobalTheory.AdIdem.mem_range_of_one_tmul_mem F E
    rw [eq_sub_of_add_eq hz'.symm, ← nsmul_eq_mul]
    exact sub_mem hz (nsmul_mem hh e)
  obtain ⟨x, hx⟩ := hint
  have hx' : (x : E) = (e : E) * y := hx
  refine ⟨⟨I, hI⟩, fun x hx => hx, x, ?_, e, heI, h, hh, ?_⟩
  · change w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) ∈
          hat1 F (Set.range (algebraMap (𝓞 E) E))
    rw [hx', eq_sub_of_add_eq hz'.symm, mul_sub, mul_comm w z, hzw, ← mul_assoc, mul_comm w]
    exact sub_mem (one_tmul_mem_adelicCompletionOfElementSet F ⟨1, map_one _⟩) (GlobalTheory.AdIdem.mul_mem_hat F E hew hh)
  · rw [hx', heE, one_tmul_natCast]
    exact hz'
end GlobalTheory.UCls.NormOne
