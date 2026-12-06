-- Prove2me | solution 1 for GlobalTheory.T.halfAdelicHom_decompose_isotropic_middle_complement
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:56:46.538657+00:00
-- url     : https://prove2.me/submissions/8698e9b9-838c-4342-8f3e-d7dd445bd9b9

import Mathlib
import Definitions.hex_a3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfAdelicHomDecomposeIsotropicMiddleComplement
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_a1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfAdelicHomDecomposeIsotropicMiddleComplementStatement
import Theorems.hex_d3.hex_a8.Thm_GlobalTheory_HalfDecomp_exists_decomp_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HalfAverage
variable {D : D7}
theorem isHalf_mul {a : AE D} {m n k : ℕ} {t : Mx D m n} (ht : IsHalf a t) (M : Matrix (Fin n) (Fin k) (AE D)) :
    IsHalf a (HMul.hMul t M : Mx D m k) := fun i j => by
  simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, ht i _]
end GlobalTheory.HalfAverage
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HalfDecomp
theorem half_decomp : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B → ∀ K : Matrix (Fin r) (Fin V.rank) D.host.E, K * C = 1 → K * B = 0 → ∀ (a : AE D) (u : WO V W), IsHalf a u → ∃ (y : Mx D W.rank r) (x : WO V' W) (t : Mx D W.rank r), IsHalf a y ∧ IsHalf a x ∧ IsHalf a t ∧ u = isoPart V W C y + midPart V V' W B x + restEmb V W K t := by
  intro D V V' W r C B hs K hKC hKB a u hu
  obtain ⟨N', hN'⟩ := exists_decomp_one V V' C B hs K hKC hKB
  refine ⟨HMul.hMul (u : Matrix (Fin W.rank) (Fin V.rank) (AE D)) (N'.map (incA D)),
    HMul.hMul (u : Matrix (Fin W.rank) (Fin V.rank) (AE D)) (B.map (incA D)),
    HMul.hMul (u : Matrix (Fin W.rank) (Fin V.rank) (AE D)) (C.map (incA D)),
    isHalf_mul hu _, isHalf_mul hu _, isHalf_mul hu _, ?_⟩
  have h1 := congrArg (fun M : Matrix (Fin V.rank) (Fin V.rank) D.host.E => M.map (incA D)) hN'
  simp only [Matrix.map_add, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h1
  simp only [isoPart, midPart, restEmb, Matrix.map_mul, Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.mul_one u, ← h1]
  simp only [Matrix.map_add _ (map_add (incA D)), Matrix.map_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel
end GlobalTheory.HalfDecomp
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B → ∀ K : Matrix (Fin r) (Fin V.rank) D.host.E, K * C = 1 → K * B = 0 → ∀ (a : AE D) (u : WO V W), IsHalf a u → ∃ (y : Mx D W.rank r) (x : WO V' W) (t : Mx D W.rank r), IsHalf a y ∧ IsHalf a x ∧ IsHalf a t ∧ u = isoPart V W C y + midPart V V' W B x + restEmb V W K t := by
  first | exact @GlobalTheory.HalfDecomp.half_decomp | exact GlobalTheory.HalfDecomp.half_decomp | (intros; apply GlobalTheory.HalfDecomp.half_decomp <;> assumption)
