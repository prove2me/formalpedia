-- Prove2me | solution 1 for GlobalTheory.CuspGeo.TrReal.det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:32:27.048832+00:00
-- url     : https://prove2.me/submissions/8b3b31d8-e9c6-4141-8811-74044a2122d2

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGram
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CuspGeo_TrReal_intVec_of_basis
import Theorems.hex_06.hex_f3.Thm_GlobalTheory_CuspGeo_TrReal_det_ne_zero
import Theorems.hex_97.hex_3e.Thm_GlobalTheory_CuspGeo_TrReal_change_basis
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TrReal
variable (I : AutInst)
namespace GlobalTheory.CuspGeo.TrReal
theorem _root_.solution {N : ℕ} {e e' : Fin N → Fin I.n → I.E} (he : IsZBasis I e) (he' : IsZBasis I e') (c : ℕ) (hc1 : 1 ≤ c)
    (B B' : Matrix (Fin N) (Fin N) ℤ) (hB : ∀ i j, (B i j : ℚ) = c * trForm I (e i) (e j))
    (hB' : ∀ i j, (B' i j : ℚ) = c * trForm I (e' i) (e' j)) : B'.det = B.det := by
  obtain ⟨Z, hZ⟩ := change_basis he (intVec_of_basis I he') c B B' hB hB'
  obtain ⟨W, hW⟩ := change_basis he' (intVec_of_basis I he) c B' B hB' hB
  have h0 := det_ne_zero he c hc1 B hB
  have e1 : B'.det = Z.det * B.det * Z.det := by rw [hZ, det_mul, det_mul, det_transpose]
  have e2 : B.det = W.det * B'.det * W.det := by rw [hW, det_mul, det_mul, det_transpose]
  have e3 : Z.det * (Z.det * W.det * W.det) = 1 := by
    refine mul_left_cancel₀ h0 ?_
    calc B.det * (Z.det * (Z.det * W.det * W.det)) = W.det * (Z.det * B.det * Z.det) * W.det := by ring
      _ = B.det * 1 := by rw [← e1, ← e2, mul_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e3 with h | h <;> rw [e1, h] <;> ring
end GlobalTheory.CuspGeo.TrReal
