-- Prove2me | solution 1 for GlobalTheory.SphTheta.TorusFirst.fT_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:36.929831+00:00
-- url     : https://prove2.me/submissions/cccc9158-6c49-440d-a2aa-795065e96ab0

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_40.hex_f6.Thm_GlobalTheory_SphTheta_TorusFirst_sub_mem_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.SphTheta
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil
section
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {M : Type} [AddCommGroup M] [Module ℂ M]
end
end GlobalTheory.SphTheta
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (hϖ : ϖ ≠ 0) {n n' : ℕ} (k : Fin (n / 2)) :
    ∀ b ∈ latT ϖ n n' k, ∃! y : Fin n' → ResF L, b - fT ϖ n n' k y ∈ intMat L (Fin n') (Fin n) := by
  intro b hb
  have hb' : ∀ r j, b r j * dTor ϖ n k j ∈ intL L := fun r j => by
    have := hb r j
    rwa [mul_diagonal] at this
  have hϖi : ϖ ∈ intL L := by
    rw [mem_intL, hU.2.2.2.1]; exact le_of_lt (by rw [← WithZero.coe_one, WithZero.coe_lt_coe]; decide)
  have hlo : ∀ r, ϖ * b r (lo n k) ∈ intL L := fun r => by
    have := hb' r (lo n k)
    unfold dTor at this
    rw [if_pos rfl, mul_comm] at this
    exact this
  have hother : ∀ r j, j ≠ lo n k → b r j ∈ intL L := fun r j hj => by
    have := hb' r j
    unfold dTor at this
    rw [if_neg hj] at this
    split_ifs at this with h
    · have e : b r j = b r j * ϖ⁻¹ * ϖ := by rw [mul_assoc, inv_mul_cancel₀ hϖ, mul_one]
      rw [e]; exact mul_mem this hϖi
    · rwa [mul_one] at this
  refine ⟨fun r => Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OV L)) (⟨ϖ * b r (lo n k), hlo r⟩ : OV L), ?_, ?_⟩
  · intro r j
    show b r j - fT ϖ n n' k _ r j ∈ intL L
    unfold fT
    split_ifs with h
    · subst h; exact (sub_mem_iff hU hϖ (hlo r) _).2 rfl
    · rw [sub_zero]; exact hother r j h
  · intro y hy
    funext r
    have := hy r (lo n k)
    change b r (lo n k) - fT ϖ n n' k y r (lo n k) ∈ intL L at this
    unfold fT at this
    rw [if_pos rfl] at this
    exact (sub_mem_iff hU hϖ (hlo r) _).1 this
