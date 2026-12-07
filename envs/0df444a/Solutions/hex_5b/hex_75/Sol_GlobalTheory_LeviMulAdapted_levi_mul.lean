-- Prove2me | solution 1 for GlobalTheory.LeviMulAdapted.levi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:46:25.999278+00:00
-- url     : https://prove2.me/submissions/9ad04778-1086-4cf3-a89c-d9b45fb75c83

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_38.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBis
import Definitions.hex_d7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementCompositionRule
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_LeviUniqueGen_levi_unique_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviMulAdapted
namespace GlobalTheory.LeviMulAdapted
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ (t u : (AE F E)ˣ) (a c d : UA σ X.J),
    IsLevi (W₁ := X₁) H t 1 a → IsLevi (W₁ := X₁) H u 1 c → IsLevi (W₁ := X₁) H (t * u) 1 d → a * c = d := by
  intro F E _ _ _ _ _ σ B n₁ X X₁ H i₀ i₁ r s r₁ s₁ hB hX _ hH t u a c d ha hc hd
  have hac : IsLevi (W₁ := X₁) H (t * u) 1 (a * c) := by
    have e : mat (a * c) = mat a * mat c := rfl
    have e1 : mat (1 : UA σ X₁.J) = 1 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [e, ← Matrix.mulVec_mulVec, hc.1, Matrix.mulVec_smul, ha.1, smul_smul, Units.val_mul, mul_comm]
    · rw [e, ← Matrix.mulVec_mulVec, hc.2.1, Matrix.mulVec_smul, ha.2.1, smul_smul, mul_inv_rev, Units.val_mul, map_mul]
    · rw [e, Matrix.mul_assoc, hc.2.2, e1, Matrix.mul_one, ha.2.2, e1, Matrix.mul_one]
  exact GlobalTheory.LeviUniqueGen.levi_unique_gen F E σ B (n₁ + 2) n₁ X X X₁ H r s i₀ i₁ hB hX hX hH (t * u) 1 (a * c) d hac hd
end GlobalTheory.LeviMulAdapted
