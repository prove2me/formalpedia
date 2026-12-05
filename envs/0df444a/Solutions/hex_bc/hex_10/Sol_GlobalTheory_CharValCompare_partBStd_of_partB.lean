-- Prove2me | solution 1 for GlobalTheory.CharValCompare.partBStd_of_partB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:56.420086+00:00
-- url     : https://prove2.me/submissions/6e74d1d6-0c62-4671-bd7e-8c959f0cb760

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_8e.hex_48.Thm_GlobalTheory_CharValCompare_unit_iff
import Theorems.hex_40.hex_9f.Thm_GlobalTheory_CharValCompare_chiFac_eq
import Theorems.hex_33.hex_a6.Thm_P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2
import Theorems.hex_ac.hex_49.Thm_GlobalTheory_CharValCompare_unit_chiF
import Theorems.hex_29.hex_b9.Thm_GlobalTheory_CharValCompare_unit_scal
import Theorems.hex_e8.hex_5b.Thm_GlobalTheory_CharValCompare_ordDet_of_std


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
theorem _root_.solution (hs : s.Ok) (hK : CharacterValuation.ChiInK s χ) {u : Z.Pr.Word} (h : ScalarCharacterTwist.PartB s χ sel mu cst u) :
    ScalarCharacterTwist.PartBStd s χ sel mu cst u := by
  intro w hw i N fr N' fr' hN hN' hf hf' h1 h1'
  obtain ⟨a1, -, -, a4, a5⟩ := h w hw i _ N fr hN hf fun P hP => ordDet_of_std (h1 P hP)
  obtain ⟨b1, -, -, b4, b5⟩ := h w hw i _ N' fr' hN' hf' fun P hP => ordDet_of_std (h1' P hP)
  refine ⟨?_, a4, b4, a5, b5, unit_scal a5 b5⟩
  rw [sig_chiDet' hs hK hN, unit_iff] at a1
  rw [sig_chiDet' hs hK hN', unit_iff] at b1
  rw [ScalarCharacterTwist.chiFJ, chiFac_eq hs hK hN hN', unit_iff]
  exact unit_chiF a1 b1 _ _
end GlobalTheory.CharValCompare
