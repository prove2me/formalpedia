-- Prove2me | solution 1 for GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes.gridNum_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:20.981756+00:00
-- url     : https://prove2.me/submissions/90c9d5fe-b000-4539-a68e-ea13d9025262

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerShiftedPlacesExistProofStatement
import Definitions.hex_2f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GridsAtPlaceLongCutNormaliserPositiveStatement
import Definitions.hex_09.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionBoundThreePlacesStatement
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfEqualTypes
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes
namespace GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes
theorem _root_.solution {C b c : ℝ} {P : M.Par} {l : ℕ} {lam : Fin (2 * P.r + P.k + 1) → ℝ}
    (h : GridNum C b c P l lam) (x : ℝ) (hx : |x| ≤ b) :
    GridNum C b c (shP P P.u (Function.update P.u' l x)) l lam := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8, ?_, h10, h11⟩
  · change |Function.update P.u' l x l| ≤ b
    rwa [Function.update_self]
  · intro s hs
    obtain ⟨ha, hb⟩ := h9 s hs
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · change lam s + 1 / 2 ≤ Function.update P.u' l x (s.val + 1)
      rw [Function.update_of_ne hne]; exact ha hne
    · change Function.update P.u' l x (s.val + 2) + 1 / 2 ≤ lam s
      rw [Function.update_of_ne hne]; exact hb hne
end GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes
