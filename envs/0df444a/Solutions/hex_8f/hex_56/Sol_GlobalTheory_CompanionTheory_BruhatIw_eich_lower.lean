-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BruhatIw.eich_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:20:52.10369+00:00
-- url     : https://prove2.me/submissions/b8094c18-67d5-41f7-9449-84071d48695d

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_8f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatIw
variable {L : Type} [Field L] {σ : L →+* L} {n : ℕ}
namespace GlobalTheory.CompanionTheory.BruhatIw
theorem _root_.solution (σ : L →+* L) {p : Fin n} {z : Fin n → L} (hz : ∀ c, p < c → z c = 0) {i j : Fin n} (hij : i < j) :
    eichM σ p z i j = 0 := by
  unfold eichM
  by_cases hi : i = p
  · subst hi; rw [if_pos rfl]; exact hz j hij
  · rw [if_neg hi]
    by_cases hj : j = p.rev
    · subst hj
      rw [if_pos rfl, if_neg hij.ne, hz i.rev (Fin.lt_rev_iff.2 hij), map_zero, neg_zero]
    · rw [if_neg hj, if_neg hij.ne]
end GlobalTheory.CompanionTheory.BruhatIw
