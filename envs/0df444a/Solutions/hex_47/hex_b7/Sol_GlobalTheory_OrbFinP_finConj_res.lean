-- Prove2me | solution 1 for GlobalTheory.OrbFinP.finConj_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:54:46.920438+00:00
-- url     : https://prove2.me/submissions/1fd58456-c507-4c04-b6d0-f1d63e0c0f00

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_fc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizer
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
import Theorems.hex_2c.hex_a7.Thm_GlobalTheory_OrbFinP_finConj_res_split
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_94.hex_04.Thm_GlobalTheory_T_unramified_extension_product_decomposition
import Theorems.hex_9d.hex_99.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_qK_eq_pow_fK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinP
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.OrbFinP
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [hK : FiniteDimensional ℚ_[p] K] (n r : ℕ)
    (hr : 0 < r) (g : GL (Fin n) K) (hg : (g : Matrix (Fin n) (Fin n) K).charpoly.Separable) :
    FinConj (Kres p K n r) (GeneralLinearGroup.map (inclK p K r).toRingHom g) := by
  obtain ⟨e, τ, -, -, -, -, -, hint⟩ :=
    GlobalTheory.T.unramified_extension_product_decomposition p K hK (ReciprocityTheory.DiscreteGroups.LocalClassField.fK p K) r (ReciprocityTheory.DiscreteGroups.LocalClassField.qK_eq_pow_fK p K hK) hr
  exact finConj_res_split p K n r _ _ (Nat.div_pos (Nat.gcd_le_right _ hr) (Nat.gcd_pos_of_pos_right _ hr))
    e hint g hg
end GlobalTheory.OrbFinP
