-- Prove2me | solution 1 for GlobalTheory.SWQ.FinAnnih.annihilator_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:59.926974+00:00
-- url     : https://prove2.me/submissions/c8a7d904-db80-4d7e-b736-390acfa8cac7

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_9f.hex_56.Thm_GlobalTheory_SWQ_FinAnnih_Bd_zero_right
import Theorems.hex_3a.hex_03.Thm_GlobalTheory_SWQ_FinAnnih_continuous_Bd_swap
import Theorems.hex_e4.hex_e9.Thm_GlobalTheory_SWQ_FinAnnih_exists_open_trivial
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
theorem solution {N : ℕ} (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) (a : Fin N → F)
    (K : Set (Fin N → Af F)) (hK : IsCompact K) :
    {y : Fin N → Af F | ∀ u ∈ K, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} ∈ 𝓝 0 := by
  obtain ⟨L, hLo, hL⟩ := exists_open_trivial ψ hψ
  have hev : ∀ᶠ y in 𝓝 (0 : Fin N → Af F), ∀ u ∈ K, Bd (Af F) a u y ∈ L := by
    refine hK.eventually_forall_of_forall_eventually fun u _ => ?_
    refine (continuous_Bd_swap a).continuousAt.preimage_mem_nhds (hLo.mem_nhds ?_)
    show Bd (Af F) a u 0 ∈ L
    rw [Bd_zero_right]; exact L.zero_mem
  exact hev.mono fun y hy u hu => hL _ (hy u hu)
