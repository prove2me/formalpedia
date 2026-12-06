-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CG.HeckeFubiniEvaluationDefect.exists_enum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:13:49.976058+00:00
-- url     : https://prove2.me/submissions/34aba7ab-0a97-4aed-a67b-1791bf94b183

import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
import Definitions.hex_5a.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfEx
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset NumberField GlobalTheory.CuspRep
open PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.CG.InfiniteConvergence
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.HeckeFubiniEvaluationDefect
theorem solution (s : Multiset ℂ) : ∀ n, Multiset.card s = n → ∃ r : Fin n → ℂ, Multiset.map r univ.val = s := by
  intro n hn
  subst hn
  refine ⟨fun i => s.toList.get (Fin.cast (Multiset.length_toList s).symm i), ?_⟩
  conv_rhs => rw [← Multiset.coe_toList s]
  rw [← Multiset.map_univ_val_equiv (Fin.castOrderIso (Multiset.length_toList s)).toEquiv]
  simp only [Multiset.map_map]
  rw [show (Finset.univ : Finset (Fin s.toList.length)).val.map ((fun i => s.toList.get (Fin.cast (Multiset.length_toList s).symm i)) ∘ ⇑(Fin.castOrderIso (Multiset.length_toList s)).toEquiv) = (Finset.univ : Finset (Fin s.toList.length)).val.map s.toList.get from by congr 1]
  rw [Fin.univ_val_map, List.ofFn_get]
