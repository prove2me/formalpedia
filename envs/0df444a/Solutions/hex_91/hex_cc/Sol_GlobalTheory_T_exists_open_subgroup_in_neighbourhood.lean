-- Prove2me | solution 1 for GlobalTheory.T.exists_open_subgroup_in_neighbourhood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:28:01.152151+00:00
-- url     : https://prove2.me/submissions/75fc58c3-55ac-4920-adbb-c01c79c86cd5

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupInNeighbourhood
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_80.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupInNeighbourhoodStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_4c.hex_9e.Thm_GlobalTheory_UnitarySmallSub_exists_open_subgroup_finite_subset
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    (∀ x, σ (σ x) = x) → ∀ {d : ℕ} (J : Matrix (Fin d) (Fin d) E), ∀ N ∈ 𝓝 (1 : UA σ J),
      ∃ U : Subgroup (UA σ J), IsOpen (U : Set (UA σ J)) ∧
        ∀ k ∈ U, (mat k).map (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) = 1 → k ∈ N := by
  first | exact @GlobalTheory.UnitarySmallSub.exists_open_subgroup_finite_subset | exact GlobalTheory.UnitarySmallSub.exists_open_subgroup_finite_subset | (intros; apply GlobalTheory.UnitarySmallSub.exists_open_subgroup_finite_subset <;> assumption)
end _root_.GlobalTheory.T
