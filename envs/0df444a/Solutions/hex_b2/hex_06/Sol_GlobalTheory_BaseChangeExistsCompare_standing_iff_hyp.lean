-- Prove2me | solution 1 for GlobalTheory.BaseChangeExistsCompare.standing_iff_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:56:45.129128+00:00
-- url     : https://prove2.me/submissions/0985f6a9-3cf1-4755-9aef-ea6fd4c7a759

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Theorems.hex_0d.hex_19.Thm_GlobalTheory_BaseChangeExistsCompare_isDefinite_iff
import Theorems.hex_02.hex_6c.Thm_GlobalTheory_BaseChangeExistsCompare_unram_of_cm
import Theorems.hex_7f.hex_10.Thm_GlobalTheory_BaseChangeExistsCompare_notOverTwo_iff
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_BaseChangeExistsCompare_unimodularAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeExistsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.BaseChangeExistsCompare
theorem _root_.solution (D : D7) (j : ℕ) : BaseChangeInertUnramified.Standing D j ↔ DefiniteFormInstances.Hyp D j := by
  letI := D.host.cmStar
  constructor
  · intro h
    exact ⟨h.cm, h.degree, fun w hw => (notOverTwo_iff D w).1 (h.inertOdd w hw),
      (D.sp.V j).rank_eq.trans h.rank, (isDefinite_iff h.cm.cmUnram _ (D.sp.V_sig j)).1 h.definite,
      fun w _ => unimodularAt D j w⟩
  · rintro ⟨h1, h2, h3, h4, h5, -⟩
    exact ⟨h1, unram_of_cm D h1, h2, fun w hw => (notOverTwo_iff D w).2 (h3 w hw),
      (D.sp.V j).rank_eq.symm.trans h4, (isDefinite_iff h1.cmUnram _ (D.sp.V_sig j)).2 h5⟩
end GlobalTheory.BaseChangeExistsCompare
