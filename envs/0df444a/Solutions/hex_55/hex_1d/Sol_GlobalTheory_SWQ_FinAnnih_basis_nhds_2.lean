-- Prove2me | solution 2 for GlobalTheory.SWQ.FinAnnih.basis_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:43:56.547749+00:00
-- url     : https://prove2.me/submissions/135116aa-16e9-4a83-adaa-61d4fa146ecd

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_37.hex_1a.Thm_GlobalTheory_SWQ_FinAnnih_exists_nat_smul_mem
import Theorems.hex_6a.hex_e6.Thm_GlobalTheory_SWQ_FinAnnih_isOpen_scaled
import Theorems.hex_4a.hex_71.Thm_GlobalTheory_SWQ_FinAnnih_isCompact_scaled
import Theorems.hex_32.hex_2c.Thm_GlobalTheory_SWQ_FinAnnih_smul_of_mem_scaled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SWQ.FinAnnih
theorem _root_.solution {N : ℕ} (U : Set (Fin N → Af F)) (hU : U ∈ 𝓝 (0 : Fin N → Af F)) :
    ∃ L : AddSubgroup (Af F), IsOpen (L : Set (Af F)) ∧ IsCompact (L : Set (Af F)) ∧
      ∀ u : Fin N → Af F, (∀ l, u l ∈ L) → u ∈ U := by
  obtain ⟨n, hn, h⟩ := exists_nat_smul_mem U hU
  refine ⟨scaled n, isOpen_scaled n, isCompact_scaled n hn, fun u hu => ?_⟩
  obtain ⟨z, hz, rfl⟩ := smul_of_mem_scaled n hn u hu
  exact h z hz
end GlobalTheory.SWQ.FinAnnih
