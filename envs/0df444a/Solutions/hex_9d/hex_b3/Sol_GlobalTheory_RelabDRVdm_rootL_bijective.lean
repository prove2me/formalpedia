-- Prove2me | solution 1 for GlobalTheory.RelabDRVdm.rootL_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:39.010037+00:00
-- url     : https://prove2.me/submissions/d2a6c86c-db0b-4109-b75c-09e506067401

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8b.hex_b8.Thm_GlobalTheory_Proof_LetterConjugation_mem_letters
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_Proof_LetterConjugation_nodup_letters
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDRVdm
open Classical
variable {D : D7} (O : Setup D)
namespace GlobalTheory.RelabDRVdm
theorem _root_.solution : Function.Bijective (GlobalTheory.RelabDR.rootL O) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨GlobalTheory.ShFam.Pad.LieGen.rootLetter_injective O.S, ?_⟩
  rw [Fintype.card_of_bijective (GlobalTheory.ShFam.Pad.LieGen.rootIdx_bijective O.S), Fintype.card_fin,
    ← Fintype.card_congr ((GlobalTheory.Proof.LetterConjugation.nodup_letters O.S.Dw).getEquivOfForallMemList _
      (GlobalTheory.Proof.LetterConjugation.mem_letters O.S.Dw)), Fintype.card_fin, GlobalTheory.ShFam.Pad.length_letters]
end GlobalTheory.RelabDRVdm
