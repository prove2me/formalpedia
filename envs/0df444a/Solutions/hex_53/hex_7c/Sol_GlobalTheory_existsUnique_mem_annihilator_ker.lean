-- Prove2me | solution 1 for GlobalTheory.existsUnique_mem_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:09:35.791467+00:00
-- url     : https://prove2.me/submissions/783f6ad3-1a9c-4ad4-8bee-5c09ef632c27

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_4d.hex_ed.Thm_GlobalTheory_mem_annihilator_ker_iff
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_eq_smul_of_mem_annihilator_ker
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory
theorem _root_.solution [Algebra.FormallyUnramified R A]
    [Algebra.EssFiniteType R A] (ε : A →ₐ[R] R) :
    ∃! e, e ∈ (RingHom.ker ε).annihilator ∧ ε e = 1 := by
  let π : A ⊗[R] A →ₐ[R] A := Algebra.TensorProduct.lift ((Algebra.ofId R A).comp ε) (AlgHom.id R A)
    fun _ _ => Commute.all _ _
  have hπ (t : A ⊗[R] A) : ε (π t) = ε (Algebra.TensorProduct.lmul' R t) := by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [π, Algebra.ofId_apply]
  have he : π (Algebra.FormallyUnramified.elem R A) ∈ (RingHom.ker ε).annihilator :=
    mem_annihilator_ker_iff.2 fun w => by
      have := congrArg π (Algebra.FormallyUnramified.one_tmul_mul_elem (R := R) w)
      simpa [π, Algebra.ofId_apply, Algebra.smul_def] using this
  have he1 : ε (π (Algebra.FormallyUnramified.elem R A)) = 1 := by
    rw [hπ, Algebra.FormallyUnramified.lmul_elem, map_one]
  refine ⟨_, ⟨he, he1⟩, fun e' he' => ?_⟩
  rw [eq_smul_of_mem_annihilator_ker he he1 he'.1, he'.2, one_smul]
end GlobalTheory
