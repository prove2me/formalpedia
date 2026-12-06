-- Prove2me | solution 1 for GlobalTheory.ThLoc.Alg.algTAll
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:34.469262+00:00
-- url     : https://prove2.me/submissions/42b97a9b-7af1-4699-9854-c17ccb56bc39

import Mathlib
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Definitions.hex_e0.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_AlgTAll
import Theorems.hex_98.hex_84.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_TA_comb
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_la_le_sat
import Theorems.hex_d4.hex_a3.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_ta_thMoved
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_MomT_FromComb_chiFac_mem
import Theorems.hex_7a.hex_ad.Thm_GlobalTheory_ThetaAlgebraic_sat_of_nsmul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.Alg
theorem solution : Formalism.L2.KerInert.AlgTAll := by
  intro D cc δ B χ hcc hδ hχ N N' L L' hA t ht α
  have hC : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have hT := GlobalTheory.Mem.Col2.JetAlgebraic.ta_thMoved B hC hA.2.2.1 hA.2.2.2
  have h := (GlobalTheory.Mem.Col2.JetAlgebraic.TA.comb (cc := cc) (δ := δ) (Finset.univ : Finset Unit)
    (fun _ => Base.chiFac χ N N' L L') (fun _ => B.thMoved N N' L L')
    (fun _ => GlobalTheory.MomT.FromComb.chiFac_mem hχ hA) (fun _ => hT)).2
  have e : (fun z => ∑ _a ∈ (Finset.univ : Finset Unit), Base.chiFac χ N N' L L' * B.thMoved N N' L L' z) =
      B.eNat χ N N' L L' := by
    funext z
    simp [Base.eNat]
  rw [e] at h
  obtain ⟨a, ha, hat⟩ := ht
  exact h t (GlobalTheory.ThetaAlgebraic.sat_of_nsmul ha
    (GlobalTheory.Mem.Col2.JetAlgebraic.la_le_sat hC hA.2.2.1 hA.2.2.2 hat)) α
