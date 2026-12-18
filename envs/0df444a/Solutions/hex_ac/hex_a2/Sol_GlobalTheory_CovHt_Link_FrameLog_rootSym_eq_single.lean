-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.FrameLog.rootSym_eq_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:45:43.327305+00:00
-- url     : https://prove2.me/submissions/0d18faea-9b4e-4026-af08-bf26e5540115

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_66.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedAdd
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_54.hex_17.Thm_GlobalTheory_RootSum_rootLetter_key
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)
namespace GlobalTheory.CovHt.Link.FrameLog
theorem _root_.solution (a : ℕ → Bool) (R : Option ℝ) (x : DV.Rt D.what₂.Tau N) :
    rootSym S.Dw a R (DV.tauEmb D x.1) x.2 = Finsupp.single (a, R, .inl ((RootSum.rootLetter S x).1,
      ((RootSum.rootLetter S x).2 : ℕ))) (if (x.2 : ℕ) < S.Dw.p then 1 else -1) := by
  have e := RootSum.rootLetter_key S x
  by_cases h : (x.2 : ℕ) < S.Dw.p
  · rw [if_pos h] at e
    rw [rootSym, if_pos h, if_pos h, e]
  · rw [if_neg h] at e
    rw [rootSym, if_neg h, if_neg h, e]
end GlobalTheory.CovHt.Link.FrameLog
