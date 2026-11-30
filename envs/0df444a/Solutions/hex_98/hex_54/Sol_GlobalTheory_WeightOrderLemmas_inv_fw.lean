-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.inv_fw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:21.126803+00:00
-- url     : https://prove2.me/submissions/89469028-2dfd-44e5-a3db-678bbf865463

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_91.hex_18.Thm_GlobalTheory_WeightOrderLemmas_cover
import Theorems.hex_27.hex_7c.Thm_GlobalTheory_WeightOrderLemmas_fw_inl
import Theorems.hex_3f.hex_84.Thm_GlobalTheory_WeightOrderLemmas_fw_inr
import Theorems.hex_86.hex_6b.Thm_GlobalTheory_WeightOrderLemmas_fw_inj
import Theorems.hex_a6.hex_52.Thm_GlobalTheory_WeightOrderLemmas_rowShift_fw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
include he
variable {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (P : MvPolynomial (Lt Ix Dw.p Dw.q n) K) : RowInv Dw.mult n K (rename (fw Dw he) P) ↔ Inv P := by
  constructor
  · intro hP
    refine ⟨fun t i i' hi c => rename_injective _ (fw_inj Dw he) ?_, fun t i i' hi c => rename_injective _ (fw_inj Dw he) ?_⟩
    · rw [← rowShift_fw Dw he (fw_inl Dw he t i) (fw_inl Dw he t i')]
      exact hP _ _ _ hi c
    · rw [← rowShift_fw Dw he (fw_inr Dw he t i) (fw_inr Dw he t i')]
      exact hP _ _ _ hi c
  · intro hP σ i i' hi c
    rcases cover he σ with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [rowShift_fw Dw he (ρ := (t, Sum.inl (Fin.cast (mult_pl Dw he _) i)))
        (ρ' := (t, Sum.inl (Fin.cast (mult_pl Dw he _) i'))) (fun _ => rfl) (fun _ => rfl), hP.1 _ _ _ hi]
    · rw [rowShift_fw Dw he (ρ := (t, Sum.inr (Fin.cast (mult_conj Dw he _) i)))
        (ρ' := (t, Sum.inr (Fin.cast (mult_conj Dw he _) i'))) (fun _ => rfl) (fun _ => rfl), hP.2 _ _ _ hi]
end GlobalTheory.WeightOrderLemmas
