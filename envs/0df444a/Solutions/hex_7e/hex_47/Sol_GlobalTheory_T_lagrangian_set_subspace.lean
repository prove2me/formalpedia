-- Prove2me | solution 1 for GlobalTheory.T.lagrangian_set_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:06.186798+00:00
-- url     : https://prove2.me/submissions/4fe73732-141a-4825-a586-47a39ecca53b

import Mathlib
import Definitions.hex_d6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_99.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspaceStatement
import Theorems.hex_83.hex_33.Thm_GlobalTheory_ArchSchB_lagSetB_isSubspace
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} (M : Model σ X W) (M₁ : Model σ X₁ W₁) (H : Plane E n n₁) (H' : Plane E d d₁),
    (0 ∈ lagSetB M M₁ H H') ∧ (∀ l ∈ lagSetB M M₁ H H', ∀ l' ∈ lagSetB M M₁ H H', l + l' ∈ lagSetB M M₁ H H') ∧
    ∀ t : ℝ, ∀ l ∈ lagSetB M M₁ H H', t • l ∈ lagSetB M M₁ H H' := by
  first | exact @GlobalTheory.ArchSchB.lagSetB_isSubspace | exact GlobalTheory.ArchSchB.lagSetB_isSubspace | (intros; apply GlobalTheory.ArchSchB.lagSetB_isSubspace <;> assumption)
end _root_.GlobalTheory.T
