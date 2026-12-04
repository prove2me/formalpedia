-- Prove2me | solution 1 for GlobalTheory.DefiniteBC.nodup_infOfWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:32:46.433184+00:00
-- url     : https://prove2.me/submissions/ccfc9aed-28e4-4ac6-8e84-03dcce1e5028

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeDistinctness
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DefiniteBC
open GlobalTheory.Branching GlobalTheory.ValCmp
namespace GlobalTheory.DefiniteBC
theorem _root_.solution {n : ℕ} (lam : DomWeight n) : (infOfWeight lam).Nodup := by
  refine Finset.univ.nodup.map fun i j h => ?_
  have h1 : lam.w i - (i : ℕ) = lam.w j - (j : ℕ) := by
    have : ((lam.w i - (i : ℕ) : ℤ) : ℂ) = ((lam.w j - (j : ℕ) : ℤ) : ℂ) := by
      push_cast
      linear_combination h
    exact_mod_cast this
  rcases lt_trichotomy i j with h | h | h
  · have := lam.anti h.le
    have : (i : ℕ) < j := h
    omega
  · exact h
  · have := lam.anti h.le
    have : (j : ℕ) < i := h
    omega
end GlobalTheory.DefiniteBC
