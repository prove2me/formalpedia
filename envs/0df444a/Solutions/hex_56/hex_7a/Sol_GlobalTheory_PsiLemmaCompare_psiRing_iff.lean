-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.psiRing_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:36:55.257081+00:00
-- url     : https://prove2.me/submissions/6472da5d-144a-409b-aef6-1618b128e131

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
omit hl [CharP k l]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (R : RingPG k l) (ψ : k⸨X⸩ →ₗ[k] k⸨X⸩) :
    OnePlusPowerCharacters.PsiRing R ψ ↔ FrobeniusBinomialReduction.PsiRing R ψ := by
  have e : {x : k⸨X⸩ | ∃ b : k⟦X⟧, x = (b : k⸨X⸩)} = Set.range (fun b : k⟦X⟧ => (b : k⸨X⸩)) := by
    ext x
    simp [eq_comm]
  unfold OnePlusPowerCharacters.PsiRing FrobeniusBinomialReduction.PsiRing
  rw [e]
  refine and_congr_right fun h => and_congr_left fun _ => ⟨fun h1 => by simpa using h1 1, fun h1 a => ?_⟩
  have := h a 1
  rwa [mul_one, h1, mul_one] at this
end GlobalTheory.PsiLemmaCompare
