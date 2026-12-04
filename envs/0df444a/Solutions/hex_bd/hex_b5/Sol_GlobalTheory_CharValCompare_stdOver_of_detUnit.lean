-- Prove2me | solution 1 for GlobalTheory.CharValCompare.stdOver_of_detUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:06.306598+00:00
-- url     : https://prove2.me/submissions/da221d1f-3303-49ed-90f2-7bf74e30d8f2

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_4e.hex_a4.Thm_GlobalTheory_CharValCompare_piT_ne_zero
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_6e.hex_d9.Thm_GlobalTheory_CharValCompare_ordDet_conj
import Theorems.hex_00.hex_9f.Thm_GlobalTheory_CharValCompare_standard_rank_one_lattice_of_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}
namespace GlobalTheory.CharValCompare
theorem _root_.solution (hZ : Z.Ok) {u : Z.Pr.Word} {n : ℕ} {N : Submodule (𝓞 Z.X.E) (Sp Z.X.E n)} (hN : IsSdLat N)
    (h : ScalarCharacterTwist.DetUnitAt (Z.Pr.vT u) N) : CharacterValuation.StdOver (Z.Pr.T u) (lat1 (detI N)) := by
  intro P hP
  apply standard_rank_one_lattice_of_det hN.1
  rw [← hZ.primes.piT_norm u] at hP
  rcases P.isPrime.mem_or_mem hP with h1 | h1
  · exact h P ((mem_divs (piT_ne_zero hZ u) P).2 h1)
  · have := ordDet_conj hN (h (conjPrime₂ P) ((mem_divs (piT_ne_zero hZ u) _).2 h1))
    rwa [conjP_conjP] at this
end GlobalTheory.CharValCompare
