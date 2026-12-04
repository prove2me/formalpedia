-- Prove2me | solution 1 for GlobalTheory.DblVacGauss.nb_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:05.100578+00:00
-- url     : https://prove2.me/submissions/54fb7f71-db94-406b-95ea-03d82a176e4c

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacGauss
open GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}
namespace GlobalTheory.DblVacGauss
theorem _root_.solution {Z : Matrix (Fin d) (Fin d) (AE F E)}
    (hZ : ∀ w ∈ GlobalTheory.InertSph.latAt W v, Z *ᵥ w ∈ GlobalTheory.InertSph.latAt W v) :
    ∀ z ∈ latD W v, nb Z *ᵥ z ∈ latD W v := by
  intro z hz
  obtain ⟨h1, h2⟩ := hz
  rw [nb, Matrix.fromBlocks_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Sum.elim_comp_inl]
    have e : (1 + Z) *ᵥ (z ∘ Sum.inl) + Z *ᵥ (z ∘ Sum.inr) = z ∘ Sum.inl + Z *ᵥ (z ∘ Sum.inl + z ∘ Sum.inr) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, add_assoc]
    rw [e]; exact add_mem h1 (hZ _ (add_mem h1 h2))
  · rw [Sum.elim_comp_inr]
    have e : (-Z) *ᵥ (z ∘ Sum.inl) + (1 - Z) *ᵥ (z ∘ Sum.inr) = z ∘ Sum.inr - Z *ᵥ (z ∘ Sum.inl + z ∘ Sum.inr) := by
      rw [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add]; abel
    rw [e]; exact sub_mem h2 (hZ _ (add_mem h1 h2))
end GlobalTheory.DblVacGauss
