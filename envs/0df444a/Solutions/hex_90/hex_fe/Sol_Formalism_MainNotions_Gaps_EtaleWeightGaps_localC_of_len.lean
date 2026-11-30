-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.localC_of_len
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:52:34.272169+00:00
-- url     : https://prove2.me/submissions/fdbf0c13-bfa5-4b6b-8496-c3bae826c68e

import Definitions.hex_d5.hex_da.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_JWMggWMem
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_a3.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalCOfLen
import Theorems.hex_98.hex_26.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ka_eq_addL_of_setC
import Theorems.hex_e3.hex_fb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_localBound
import Theorems.hex_45.hex_41.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_nu_le_comb
import Theorems.hex_4c.hex_ce.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_span_Thc_of_hypC
import Theorems.hex_31.hex_a6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theta_le_msup_of_hypC
import Theorems.hex_ee.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_vEt_nonneg_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution
    (hLB : ∀ (j : ℕ) (X : PJ D B P j) (ka wL wF : WeightFamilies.Wt D j), LenBase (X := X) (ka := ka) (wL := wL) (wF := wF))
    (hLP : ∀ (j : ℕ) (X : PJ D B P j) (ka wL wF : WeightFamilies.Wt D j), LenPoleL (X := X) (ka := ka) (wL := wL) (wF := wF)) :
    LocalC D B P := by
  intro large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus hHyp hLat hSup hLAM hQ
    G Gc PH Prw Pet Pd hTW hTTh hTZ hTQ hTEt hDH hDS hDL hPG hSRd hSRho hSRhoP hPD hCB
    la Q hB hC hTie hLift hCZ hCM hIla e he V' hV'
  have hΘ := theta_le_msup_of_hypC (X j h1 h2) S hHyp
  have hspK := (span_Thc_of_hypC hHyp).2.2
  obtain ⟨-, hSet, -, -, hH2, -⟩ := hHyp
  have hka := ka_eq_addL_of_setC hSet
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT0, hDT, -⟩ := hSet
  have hok : Q.Ok S K.CRm T (cc D large₂ C2 A2 CR wL) := ⟨hB, hC, hTie, hCZ, hCM⟩
  have hw : ∀ k, G.w k ∈ (X j h1 h2).WWc S.sW wL := by
    intro k
    rw [← hTW.1]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hth'M : ∀ i, G.th' i ∈ B.Mlat j wF := fun i => hH2.2.1 (hTTh i).1
  exact localBound G la Q S K.CRm (cc D large₂ C2 A2 CR wL) e (nus la) hka hLat hΘ hspK hT0 hDT hw hTW.2.1
    (fun i => (hTTh i).1) hth'M
    (fun k => (hTZ.1 k).1) (fun k => (hTZ.1 k).2.1) (fun k => (hTZ.1 k).2.2.2) hTZ.2.1 hTZ.2.2
    hTQ.2.1 hTQ.2.2.1 hB hC hTie hCM
    (fun ζ => vEt_nonneg_comb hCB Q ζ) (fun ζ => nu_le_comb hCB Q hTie ζ) he
    (hLB j (X j h1 h2) ka wL wF G la Q S K.CRm T (cc D large₂ C2 A2 CR wL) hok hth'M hw hIla)
    (hLP j (X j h1 h2) ka wL wF G la Q S K.CRm T e (cc D large₂ C2 A2 CR wL) hok hLift hw)
    V' hV'
end Formalism.MainNotions.Gaps.EtaleWeightGaps
