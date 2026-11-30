-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.AdmissibleLieWords.ubl_invpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:43:35.500896+00:00
-- url     : https://prove2.me/submissions/28a6f585-559f-4af4-a3d0-d4832da978d9

import Definitions.hex_1a.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordLengthLe
import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Theorems.hex_25.hex_c2.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_congr
import Theorems.hex_1e.hex_2f.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_poly_H
import Theorems.hex_d5.hex_16.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_fdb
import Theorems.hex_5f.hex_e3.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_normSq_cd
import Theorems.hex_ef.hex_49.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_zinv_cd
import Theorems.hex_91.hex_e0.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_zinv_eq
import Theorems.hex_2e.hex_71.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_zinv_bound
import Theorems.hex_5c.hex_64.Thm_Formalism_FourierDecayAlt_P_poly_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.AdmissibleLieWords
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.AdmissibleLieWords
theorem _root_.solution {d : ℕ} {P : Mat k r → ℂ} (hP : U.IsPolyDeg d P) {S : Set (Mat k r)} (hSG : S ⊆ GV k r)
    {c : ℝ} (hc : 0 < c) (hS : ∀ g ∈ S, c ≤ Complex.normSq (P g)) (m n : ℕ) :
    UBL (fun g => (P g)⁻¹ ^ m) S n 0 d := by
  obtain ⟨hPc, -⟩ := Formalism.FourierDecayAlt.P.poly_adm (n := n) hP
  obtain ⟨M, hM⟩ := poly_H hP n
  have hV : IsOpen {g : Mat k r | c / 2 < Complex.normSq (P g)} :=
    isOpen_lt continuous_const (normSq_cd.continuous.comp hPc.continuous)
  have hSV : S ⊆ {g : Mat k r | c / 2 < Complex.normSq (P g)} := fun g hg => by
    show c / 2 < Complex.normSq (P g)
    linarith [hS g hg]
  refine ubl_congr hV hSV hSG (f₂ := fun g => zinv c m (P g)) (fun g _ hgV => (zinv_eq hc m (le_of_lt hgV)).symm) ?_
  exact ubl_fdb P hPc S hSG {z : ℂ | c ≤ Complex.normSq z} hS d n M hM (zinv c m) (zinv_cd hc m)
    (fun j => zinv_bound hc m j)
end Formalism.FourierDecayAlt.P.AdmissibleLieWords
