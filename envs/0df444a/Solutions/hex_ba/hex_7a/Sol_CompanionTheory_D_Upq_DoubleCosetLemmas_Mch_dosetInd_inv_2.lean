-- Prove2me | solution 2 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.dosetInd_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:11.90978+00:00
-- url     : https://prove2.me/submissions/cfcc9911-9e41-4e52-a9b2-28a847582a80

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_a2.hex_8f.Thm_Formalism_UG_P_dosetInd_of_mem
import Theorems.hex_38.hex_a9.Thm_GlobalTheory_WeylGL_dosetInd_of_mem
import Theorems.hex_59.hex_54.Thm_GlobalTheory_WeylGL_dosetInd_of_not


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution {G : Type} [Group G] (J : Subgroup G) (g : G) :
    (fun x => dosetInd ℂ J g x⁻¹) = dosetInd ℂ J g⁻¹ := by
  funext x
  by_cases h : ∃ a ∈ J, ∃ b ∈ J, x = a * g⁻¹ * b
  · rw [dosetInd_of_mem h]
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact dosetInd_of_mem ⟨_, inv_mem hb, _, inv_mem ha, by group⟩
  · rw [dosetInd_of_not h]
    refine dosetInd_of_not fun ⟨a, ha, b, hb, e⟩ => h ⟨_, inv_mem hb, _, inv_mem ha, ?_⟩
    rw [← inv_inv x, e]; group
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
