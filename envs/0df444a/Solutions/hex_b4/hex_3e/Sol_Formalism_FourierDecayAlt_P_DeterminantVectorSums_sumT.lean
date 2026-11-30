-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.DeterminantVectorSums.sumT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:10:11.086983+00:00
-- url     : https://prove2.me/submissions/812db818-90cc-44f5-8501-7762776d3bbb

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_a4.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarSumLemmas
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_db.hex_30.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_sumA
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DeterminantVectorSums
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {A : Type} [Ring A] [Algebra ℂ A] {N : ℕ} (E : Fin (N + 1) → Fin (N + 1) → A)
namespace Formalism.FourierDecayAlt.P.DeterminantVectorSums
theorem _root_.solution (hE : GlRel E) (w : ℂ) (j c : Fin (N + 1)) :
    ∑ l, Tch E (w - 1) j l * Tm E w c l = if c = j then qdet E w else 0 := by
  have h := QuantumMinorExpansion.sumA E hE id id j c w
  simp only [Function.id_comp, id_eq, zs] at h
  have h2 := congrArg (fun z => ((-1 : ℂ) ^ (j : ℕ)) • z) h
  simp only [Finset.smul_sum, smul_smul, ← pow_add] at h2
  simp only [Tch, smul_mul_assoc]
  rw [h2]
  split_ifs
  · rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]
    rfl
  · rw [smul_zero]
end Formalism.FourierDecayAlt.P.DeterminantVectorSums
