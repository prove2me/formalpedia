-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.mem_supp_aF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:06:41.902245+00:00
-- url     : https://prove2.me/submissions/6f805dd3-f1d6-44fa-92f5-b0665cd2b859

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
open Formalism.FourierDecayAlt.P.CutBP.LatticeNorms
namespace Formalism.FourierDecayAlt.P.CutBP.LatticeNorms
theorem _root_.solution {n : ℕ} (S : Finset (Finset (Fin n))) (co : Finset (Fin n) → ℂ) (ν : Fin n → ℤ)
    (hν : ν ∈ (aF S co).support) : ∃ I ∈ S, ν = eI I := by
  classical
  have h1 := Finsupp.mapDomain_support hν
  rw [Finset.mem_image] at h1
  obtain ⟨I, hI, rfl⟩ := h1
  exact ⟨I, Finsupp.support_onFinset_subset hI, rfl⟩
end Formalism.FourierDecayAlt.P.CutBP.LatticeNorms
