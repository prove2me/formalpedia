-- Prove2me | solution 1 for GlobalTheory.RatCount.exists_nat_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:10:45.204823+00:00
-- url     : https://prove2.me/submissions/11e9a3aa-4a36-4015-8951-b39e7a881436

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_bf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RatCount
namespace GlobalTheory.RatCount
theorem _root_.solution {E : Type} [Field E] [NumberField E] {κ : Type} [Finite κ] (A : κ → E) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, IsIntegral ℤ ((m : E) * A i) := by
  classical
  haveI := Fintype.ofFinite κ
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image A)
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun i => ?_⟩
  have h1 := h (A i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [zsmul_eq_mul] at h1
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice y with e | e <;> rw [e]
  · exact h1
  · rw [Int.cast_neg, neg_mul]; exact h1.neg
end GlobalTheory.RatCount
