-- Prove2me | solution 1 for GlobalTheory.CharValCompare.chiDet_vp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:07:10.418712+00:00
-- url     : https://prove2.me/submissions/075d7d7e-0fbe-4cb7-a07e-87a9900fcd14

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_c3.hex_8b.Thm_GlobalTheory_CharValCompare_vpLat_eq
import Theorems.hex_ae.hex_08.Thm_GlobalTheory_CharValCompare_isSdLat_vpLat
import Theorems.hex_cb.hex_62.Thm_GlobalTheory_CharValCompare_chiVp_eq
import Theorems.hex_33.hex_a6.Thm_P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2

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
theorem _root_.solution (hs : s.Ok) (hK : CharacterValuation.ChiInK s χ) (P : HeightOneSpectrum (𝓞 Z.X.E)) :
    ScalarCharacterTwist.chiDet s χ (ScalarCharacterTwist.vpLat P) = s.σ₀ (CharacterValuation.chiVp s χ P) := by
  rw [vpLat_eq, chiVp_eq, sig_chiDet' hs hK (isSdLat_vpLat P)]
end GlobalTheory.CharValCompare
