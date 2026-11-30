-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_cpcm_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:58:16.143327+00:00
-- url     : https://prove2.me/submissions/fbd933cf-e9f4-4107-84ec-a663ff2bdeac

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_ba.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_phys
import Theorems.hex_0b.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_phys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {i a : Fin n} (j b : Fin n) (hia : ε i = true ∧ ε a = false)
    {S T : Finset (Fin (n * n))} (hS : S ⊆ lfPhysModes ε) (hT : ¬ T ⊆ lfPhysModes ε) :
    (fockBasis n).repr ((cpFock i a * cmFock j b) (fockBasis n S)) T = 0 := by
  obtain ⟨c, U, hU, hcm⟩ := lf_cm_phys (ε := ε) j b hS
  obtain ⟨c', U', hU', hcp⟩ := lf_cp_phys hia hU
  have e : (cpFock i a * cmFock j b) (fockBasis n S) = (c * c') • fockBasis n U' := by
    show cpFock i a (cmFock j b (fockBasis n S)) = _
    rw [hcm, map_smul, hcp, smul_smul]
  rw [e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
  rintro rfl
  exact hT hU'
end ReciprocityTheory.ChartRestriction.DS
