-- Prove2me | solution 1 for GlobalTheory.SepReal.embH_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:27.142173+00:00
-- url     : https://prove2.me/submissions/053cc6f0-c3ee-4711-8932-39df5a82b003

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Theorems.hex_06.hex_7e.Thm_GlobalTheory_SepReal_embH_conj
import Theorems.hex_50.hex_5f.Thm_GlobalTheory_SepReal_embH_jm
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_SepReal_embH_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}
variable (e : Option (Fin n) ≃ Fin (n + 1)) {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}
namespace GlobalTheory.SepReal
theorem _root_.solution (hs : Signs e ε ε') {h : Mat n} (hh : h ∈ UJset ε') : embH e h ∈ UJset ε := by
  have h1 : hᴴ * Jm ε' * h = Jm ε' := hh
  show (embH e h)ᴴ * Jm ε * embH e h = Jm ε
  rw [embH_jm e hs, embH_conj, ← embH_mul, ← embH_mul, h1]
end GlobalTheory.SepReal
