-- Prove2me | solution 1 for GlobalTheory.HilbGlue.isSheaf_hilbFunctor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:28.168766+00:00
-- url     : https://prove2.me/submissions/4d642bbe-ab2f-4a1a-b121-61bd3a60cbea

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_18.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRepresentableOfCover
import Definitions.hex_7e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertPointEqOfOpenCoverStatement
import Definitions.hex_ba.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertPointGlueOpenCoverStatement
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFunctorLocalRepresentingDataOfRestrictStatement
import Definitions.hex_81.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfRepresentsHilbertFunctorOfLocalStatement
import Definitions.hex_b5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbertSchemeRepresentableOfOpenCover
import Theorems.hex_cf.hex_8a.Thm_GlobalTheory_T_hilbert_point_eq_of_open_cover
import Theorems.hex_23.hex_d6.Thm_GlobalTheory_T_hilbert_point_glue_open_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch GlobalTheory.HilbGlue Opposite
namespace GlobalTheory.HilbGlue
theorem _root_.solution {S Z : Scheme.{0}} (z : Z ⟶ S) (r : ℕ) :
    Presieve.IsSheaf Scheme.zariskiTopology (hilbFunctor z r) := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro Y P hP
  obtain ⟨(𝒰 : Scheme.OpenCover Y), rfl⟩ := Scheme.exists_cover_of_mem_pretopology hP
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact existsUnique_of_exists_of_unique (GlobalTheory.T.hilbert_point_glue_open_cover z r Y 𝒰 x fun i j R b c h => hx i j R b c h)
    fun y y' h h' => GlobalTheory.T.hilbert_point_eq_of_open_cover z r Y 𝒰 y y' fun i => (h i).trans (h' i).symm
end GlobalTheory.HilbGlue
