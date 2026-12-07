-- Prove2me | solution 1 for GlobalTheory.T.unitary_local_torus_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:33.400101+00:00
-- url     : https://prove2.me/submissions/2a9b1f90-1ec1-4278-bd86-45b5afe86cc0

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorizationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_75.hex_ea.Thm_GlobalTheory_PlaneLeviAt_exists_isLevi_at
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r s r₁ s₁ : ℕ),
    B.IsGood σ → W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ (v : Pl F) (t : (AE F E)ˣ), At (F := F) (evFin F v) (t.1 - 1) → ∀ h₁ : UA σ W₁.J, h₁ ∈ UAt σ W₁ (evFin F v) →
      ∃ m : UA σ W.J, IsLevi H' t h₁ m ∧ m ∈ UAt σ W (evFin F v) := by
  first | exact @GlobalTheory.PlaneLeviAt.exists_isLevi_at | exact GlobalTheory.PlaneLeviAt.exists_isLevi_at | (intros; apply GlobalTheory.PlaneLeviAt.exists_isLevi_at <;> assumption)
end _root_.GlobalTheory.T
