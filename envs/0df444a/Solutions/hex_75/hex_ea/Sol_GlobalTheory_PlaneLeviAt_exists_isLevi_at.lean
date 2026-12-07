-- Prove2me | solution 1 for GlobalTheory.PlaneLeviAt.exists_isLevi_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:13.889845+00:00
-- url     : https://prove2.me/submissions/7579a8ae-de8c-453f-88ae-43e9c5d56fb0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_PlaneLeviAt_leviT_mul
import Theorems.hex_f5.hex_8d.Thm_GlobalTheory_PlaneLeviAt_leviT_one
import Theorems.hex_17.hex_01.Thm_GlobalTheory_PlaneLeviAt_leviT_frame
import Theorems.hex_ca.hex_52.Thm_GlobalTheory_PlaneLeviAt_leviT_unitary
import Theorems.hex_97.hex_b2.Thm_GlobalTheory_PlaneLeviAt_leviT_cols
import Theorems.hex_0a.hex_2c.Thm_GlobalTheory_PlaneLeviAt_at_mul
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_PlaneLeviAt_at_blkT
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_1f.hex_78.Thm_GlobalTheory_AdelicPlaneLevi_sigma_invol
import Theorems.hex_b2.hex_a5.Thm_GlobalTheory_PlaneLeviExt_S_T
import Theorems.hex_bf.hex_9a.Thm_GlobalTheory_PlaneLeviExt_isUnit_sq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviAt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaneLeviAt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r s r₁ s₁ : ℕ),
    B.IsGood σ → W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ (v : Pl F) (t : (AE F E)ˣ), At (F := F) (evFin F v) (t.1 - 1) → ∀ h₁ : UA σ W₁.J, h₁ ∈ UAt σ W₁ (evFin F v) →
      ∃ m : UA σ W.J, IsLevi H' t h₁ m ∧ m ∈ UAt σ W (evFin F v) := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' i₀ i₁ r s r₁ s₁ hB hW hW₁ hA v t ht h₁ hh₁
  have hσ : ∀ z, σ (σ z) = z := GlobalTheory.AdelicPlaneLevi.sigma_invol hB.cm
  have hu := isUnit_sq σ hσ B hW hW₁ hA
  have hinv : mat h₁ * mat h₁⁻¹ = 1 := by
    show ((h₁.1 * (h₁⁻¹).1 : GL (Fin d₁) (AE F E)) : Matrix (Fin d₁) (Fin d₁) (AE F E)) = 1
    rw [← Subgroup.coe_mul, mul_inv_cancel]; rfl
  have hinv' : mat h₁⁻¹ * mat h₁ = 1 := by
    show (((h₁⁻¹).1 * h₁.1 : GL (Fin d₁) (AE F E)) : Matrix (Fin d₁) (Fin d₁) (AE F E)) = 1
    rw [← Subgroup.coe_mul, inv_mul_cancel]; rfl
  let mU : GL (Fin d) (AE F E) := ⟨leviT σ hA.rank H' t (mat h₁), leviT σ hA.rank H' t⁻¹ (mat h₁⁻¹),
    by rw [leviT_mul σ hu, hinv, mul_inv_cancel, leviT_one σ hu],
    by rw [leviT_mul σ hu, hinv', inv_mul_cancel, leviT_one σ hu]⟩
  have hmem : mU ∈ UG (cA σ) (incM F W.J) := leviT_unitary σ hσ B hW hA hu t (mat h₁) h₁.2
  refine ⟨⟨mU, hmem⟩, leviT_cols σ _ t (mat h₁) (leviT_frame σ hu t (mat h₁)), ?_⟩
  show At (evFin F v) (leviT σ hA.rank H' t (mat h₁) - 1)
  have e : leviT σ hA.rank H' t (mat h₁) - 1 =
      incM F (frame H') * (blkT σ t (mat h₁) - 1) * incM F (coframe hA.rank H') := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, S_T hu]; rfl
  rw [e]
  exact at_mul _ _ _ _ (at_blkT _ σ t _ ht hh₁)
end GlobalTheory.PlaneLeviAt
