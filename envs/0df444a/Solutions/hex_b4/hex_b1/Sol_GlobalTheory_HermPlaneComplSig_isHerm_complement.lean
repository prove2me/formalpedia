-- Prove2me | solution 1 for GlobalTheory.HermPlaneComplSig.isHerm_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:18.85088+00:00
-- url     : https://prove2.me/submissions/f4286403-54f1-4ccc-a9c4-9d5420dfff7f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_2c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermComplement
import Theorems.hex_1d.hex_cd.Thm_GlobalTheory_HermPlaneCompl_isHerm_compl
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.HermPlaneComplSig
namespace GlobalTheory.HermPlaneComplSig
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    B.IsGood σ → Y.IsHerm σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ → 1 ≤ s ∧ Y₁.IsHerm σ B (r - 1) (s - 1) := by
  intro F E _ _ _ _ _ σ B n n₁ Y Y₁ H i₀ i₁ r s hB hY hH
  have h1 := GlobalTheory.HermPlaneCompl.isHerm_compl hB hY hH
  refine ⟨?_, h1⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have a := (hY.sig w).1
  have b := (h1.sig w).1
  have c := hH.rank
  omega
end GlobalTheory.HermPlaneComplSig
