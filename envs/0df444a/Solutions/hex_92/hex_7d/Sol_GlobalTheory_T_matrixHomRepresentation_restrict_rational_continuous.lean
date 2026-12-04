-- Prove2me | solution 1 for GlobalTheory.T.matrixHomRepresentation_restrict_rational_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:56.481644+00:00
-- url     : https://prove2.me/submissions/f35a30ff-0168-404a-b1b4-8a5acb7318b2

import Mathlib
import Definitions.hex_88.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomRepresentationRestrictRationalContinuou
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KroneckerTransposeMulVec
import Definitions.hex_e6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomRepresentationRestrictRationalContinuouStatement
import Theorems.hex_33.hex_72.Thm_GlobalTheory_PMon_isRat_homRep_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (K K' : FinExt l) (hK : K.1 ≤ K'.1) (r : ℕ) (ρ : ↥(GK K) →* GL (a ⊕ b) ↥(MaximalUnramifiedExtension l)) (ρ₁ : ↥(GK K) →* GL a ↥(MaximalUnramifiedExtension l)) (ρ₂ : ↥(GK K) →* GL b ↥(MaximalUnramifiedExtension l)) (c : ↥(GK K) → Matrix a b ↥(MaximalUnramifiedExtension l)), IsRat r ρ → (∀ g, (ρ g : Matrix (a ⊕ b) (a ⊕ b) ↥(MaximalUnramifiedExtension l)) = Matrix.fromBlocks (ρ₁ g : Matrix a a ↥(MaximalUnramifiedExtension l)) (c g) 0 (ρ₂ g : Matrix b b ↥(MaximalUnramifiedExtension l))) → IsRat r (homRep (ρ₁.comp (Subgroup.inclusion (GK_le hK))) (ρ₂.comp (Subgroup.inclusion (GK_le hK)))) := by
  first | exact @GlobalTheory.PMon.isRat_homRep_restrict | exact GlobalTheory.PMon.isRat_homRep_restrict | (intros; apply GlobalTheory.PMon.isRat_homRep_restrict <;> assumption)
end _root_.GlobalTheory.T
