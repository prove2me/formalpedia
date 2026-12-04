-- Prove2me | solution 1 for GlobalTheory.CharValCompare.chiDet_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:38:08.659725+00:00
-- url     : https://prove2.me/submissions/b87a1b59-cbec-4eb4-8bc5-6526afb48b38

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_f8.hex_fb.Thm_GlobalTheory_CharValCompare_normOne_detIdeal_transportedLattice
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_CharValCompare_chi_ne_zero
import Theorems.hex_74.hex_2e.Thm_GlobalTheory_CharValCompare_sig_chiDet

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
variable {D : D7} {X : Fields} (s : Seam D X) {χ : TaylorLogMetric.IdE D → ℂ}
variable {s}
namespace GlobalTheory.CharValCompare
theorem _root_.solution (hs : s.Ok) (hχ : TaylorLogMetric.IsChi D χ) (hK : CharacterValuation.ChiInK s χ) {n : ℕ} {N : Submodule (𝓞 X.E) (Sp X.E n)}
    (hN : IsSdLat N) : CharacterValuation.chiDet s χ N ≠ 0 := fun h =>
  chi_ne_zero hs hχ (normOne_detIdeal_transportedLattice hs hN) (by rw [← sig_chiDet hs hK hN, h, map_zero])
end GlobalTheory.CharValCompare
