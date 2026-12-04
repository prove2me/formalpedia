-- Prove2me | solution 1 for GlobalTheory.CharValCompare.hasVal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:31.800262+00:00
-- url     : https://prove2.me/submissions/6973103c-84c7-40ce-9387-db391d8d6fb5

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_8c.hex_64.Thm_Formalism_L2_Col_eW_pos
import Theorems.hex_11.hex_bd.Thm_GlobalTheory_CharValCompare_ordE_prime
import Theorems.hex_2b.hex_29.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScalarCharacterTwist_hasVal_vp_iff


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
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
namespace GlobalTheory.CharValCompare
theorem _root_.solution [StarRing K] (w : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (h : ((p : ℕ) : 𝓞 K) ∈ w.asIdeal) (k : K) (r : ℚ) :
    ScalarCharacterTwist.HasVal_vp σ w (σ k) r ↔ k ≠ 0 ∧ CharacterValuation.val_vp w p k = r := by
  have h0 : (eW w : ℚ) ≠ 0 := by exact_mod_cast (eW_pos w).ne'
  rw [ScalarCharacterTwist.hasVal_vp_iff, CharacterValuation.val_vp, ordE_prime w hp h, Int.cast_natCast, div_eq_iff h0]
end GlobalTheory.CharValCompare
