-- Prove2me | solution 1 for GlobalTheory.UnitaryHighestWeight.exists_isHCTypeU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:08:48.086281+00:00
-- url     : https://prove2.me/submissions/414e0895-7a27-49f8-bd30-d8a73d80b555

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_02.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRepStatement
import Definitions.hex_a6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpanStatement
import Definitions.hex_20.hex_d0.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantCompactSpan
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Theorems.hex_eb.hex_12.Thm_GlobalTheory_UnitaryHighestWeight_mem_K_iff
import Theorems.hex_9a.hex_ad.Thm_GlobalTheory_UnitaryHighestWeight_isWtOn_of_isWeight
import Theorems.hex_3e.hex_37.Thm_GlobalTheory_UnitaryHighestWeight_isWeight_of_isWtOn
import Theorems.hex_0a.hex_3a.Thm_GlobalTheory_UnitaryHighestWeight_stable_of_derived
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_3e.hex_9d.Thm_Formalism_REAL_highestWeightExists_holds
import Theorems.hex_34.hex_fa.Thm_Formalism_REAL_isUnitary_kUnit
import Theorems.hex_f4.hex_5e.Thm_GlobalTheory_T_exists_derivedAction_finiteDimUnitaryRep
import Theorems.hex_ac.hex_f4.Thm_GlobalTheory_T_weight_compactDominance_of_mem_highestWeightSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitaryHighestWeight
open PI.UpqRep
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin k) (Fin k) ℂ → (W →L[ℂ] W)}
namespace GlobalTheory.UnitaryHighestWeight
theorem _root_.solution : ∀ (k : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W] (π : Matrix (Fin k) (Fin k) ℂ → (W →L[ℂ] W)), PI.UpqRep.IsURepOn (PI.UpqRep.UJset (PI.UpqRep.allPos k)) π → (∀ S : Submodule ℂ W, (∀ g ∈ PI.UpqRep.UJset (PI.UpqRep.allPos k), ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤) → ∃ u, PI.UpqRep.IsHCTypeU k u π := by
  intro k W _ _ _ _ π hπ hirr
  obtain ⟨E, hgl, hun, hE⟩ := GlobalTheory.T.exists_derivedAction_finiteDimUnitaryRep k W π hπ
  obtain ⟨x, -, hx, Λ, hΛ⟩ := Formalism.REAL.highestWeightExists_holds W k (allPos k) E ⊤ inferInstance
    (Formalism.REAL.glRel_kRel _ E hgl) (Formalism.REAL.isUnitary_kUnit _ E hun) (fun _ _ _ _ _ => trivial) top_ne_bot
  have hxm : x ∈ Formalism.REAL.kSpan (allPos k) E x := Submodule.mem_sInf.2 fun S hS => hS.1
  have hst : Formalism.REAL.KStable (allPos k) E (Formalism.REAL.kSpan (allPos k) E x) := fun a b hab y hy =>
    Submodule.mem_sInf.2 fun S hS => hS.2 a b hab y (Submodule.mem_sInf.1 hy S hS)
  have htop : Formalism.REAL.kSpan (allPos k) E x = ⊤ := by
    rcases hirr _ (stable_of_derived hπ E hE _ hst) with h | h
    · rw [h] at hxm
      exact absurd hxm hx
    · exact h
  refine ⟨Λ - rhoN (allPos k) + rhoC (allPos k), inferInstance, inferInstance, hπ, ?_⟩
  have hl : lowK (allPos k) (Λ - rhoN (allPos k) + rhoC (allPos k)) = Λ := by
    unfold lowK
    abel
  rw [hl]
  refine ⟨inferInstance, fun _ _ _ _ => trivial, fun S _ hS => hirr S fun g hg => hS g ((mem_K_iff g).2 hg),
    ⟨x, trivial, hx, isWtOn_of_isWeight hπ E hE Λ x hΛ.1⟩, fun μ v _ hv hw => ?_⟩
  exact GlobalTheory.T.weight_compactDominance_of_mem_highestWeightSpan k W E Λ μ x v hgl hun hΛ (htop ▸ trivial) hv (isWeight_of_isWtOn E hE μ v hw)
end GlobalTheory.UnitaryHighestWeight
