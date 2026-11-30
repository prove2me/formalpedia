-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.enumD_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:53.788197+00:00
-- url     : https://prove2.me/submissions/b49d3809-bd36-4ec8-a3b7-d2955947617a

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan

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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution {a : ℕ} (D : {D : Finset (E n d) // D.card = a}) (e : E n d) (he : e ∈ D.1) :
    ∃ i, enumD D i = e := by
  have h1 : finSumFinEquiv e ∈ D.1.map finSumFinEquiv.toEmbedding := Finset.mem_map_of_mem _ he
  have h2 := Finset.range_orderEmbOfFin (D.1.map finSumFinEquiv.toEmbedding) (k := a) (by simpa using D.2)
  have h3 : finSumFinEquiv e ∈ Set.range ((D.1.map finSumFinEquiv.toEmbedding).orderEmbOfFin (k := a)
      (by simpa using D.2)) := by
    rw [h2]; exact h1
  obtain ⟨i, hi⟩ := h3
  exact ⟨i, by simp [enumD, hi]⟩
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
