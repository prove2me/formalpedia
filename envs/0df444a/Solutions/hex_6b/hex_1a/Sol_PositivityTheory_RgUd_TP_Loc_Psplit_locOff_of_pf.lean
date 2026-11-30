-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.locOff_of_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:33.38198+00:00
-- url     : https://prove2.me/submissions/fbdce820-b9e4-4a33-85f0-1a9b5c8c185b

import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Definitions.hex_15.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ContinuousCp
import Definitions.hex_18.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_Psplit
import Theorems.hex_a6.hex_2e.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_fib_split
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_c6.Thm_GroundTheory_Automorphic_Whittaker_supportedIn_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution : PositivityTheory.RgUd.TP.Loc.Split k → PositivityTheory.RgUd.TP.Loc.LocChi k → LocOff k := by
  intro hSp hLC n Z _hZ hP ξ hS hI U hU hUp
  refine hLC n Z U hU (fun χ ξ' hS' hI' f hf => ?_) ξ hS hI
  obtain ⟨m, F, hF, hi⟩ := hP χ
  obtain ⟨η, hη, hsum⟩ := fib_split hSp Z χ F hF ξ' hS' hI'
  rw [hsum f (supportedIn_mono (subset_univ _) hf)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hi i with ⟨c, hc, hnil⟩ | hv
  · refine (hη i).1 f (supportedIn_mono (subset_univ _) hf) fun p hp => ?_
    by_contra h0
    exact ((hUp p (hf.2 h0)).2) ⟨⟨c, hc, hnil p.1 hp.1⟩, (hF.1 i).2.1 hp.1⟩
  · exact hv (η i) (hη i).1 (hη i).2 f (supportedIn_mono (fun p hp => (hUp p hp).1) hf)
end PositivityTheory.RgUd.TP.Loc.Psplit
