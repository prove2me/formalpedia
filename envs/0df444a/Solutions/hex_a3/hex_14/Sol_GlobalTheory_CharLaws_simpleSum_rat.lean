-- Prove2me | solution 1 for GlobalTheory.CharLaws.simpleSum_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:44.053484+00:00
-- url     : https://prove2.me/submissions/9d138490-d873-4810-a1fe-cf20944934ef

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Theorems.hex_1e.hex_2a.Thm_GlobalTheory_CharLaws_upSum_rat
import Theorems.hex_e3.hex_99.Thm_GlobalTheory_CharLaws_ratV_dotProduct
import Theorems.hex_6a.hex_7b.Thm_GlobalTheory_CharLaws_ell_eq
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CharLaws
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.CharLaws
theorem _root_.solution (z : Fin S₀.rank → D.host.E) {γ : GA D S} (hγ : γ ∈ GQ S) :
    ∃ x : D.host.E, simpleSum d z γ = incA D x := by
  obtain ⟨M, hM⟩ := (mem_GQ_iff S γ).1 hγ
  have hM' : rat M = mt S γ := hM
  have hb : blockX d γ = rat (d.qX * (M * d.e)) := by
    rw [blockX, ← hM', rat_mul, rat_mul]; rfl
  have hc : coefX d z γ = ratV ((d.qX * (M * d.i₀)) *ᵥ z) := by
    rw [coefX, ← hM', ratV_mulVec, rat_mul, rat_mul]; rfl
  rw [simpleSum, hb, hc, upSum_rat, ell_eq, ratV_dotProduct, ← map_add]
  exact ⟨_, rfl⟩
end GlobalTheory.CharLaws
