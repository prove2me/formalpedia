-- Prove2me | solution 1 for P2M_GlobalTheory_TorsionBoundCompare_fixed__RW_5c54c86ec8ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:32:21.902901+00:00
-- url     : https://prove2.me/submissions/aa674428-7ebc-4566-8f13-4a216acba1b7

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Theorems.hex_4f.hex_74.Thm_GlobalTheory_TorsionBoundCompare_cf_map
import Theorems.hex_a5.hex_8e.Thm_GlobalTheory_TorsionBoundCompare_cf_sum
import Theorems.hex_5e.hex_29.Thm_GlobalTheory_TorsionBoundCompare_freeOL
import Theorems.hex_54.hex_0c.Thm_GlobalTheory_TorsionBoundCompare_finOL
import Theorems.hex_28.hex_70.Thm_GlobalTheory_TorsionBoundCompare_fixed_frob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (LL : FinExt l) (x : RW LL) (hx : φRW LL x = x) :
    ∃ c : ↥(OL LL), x = algebraMap ↥(OL LL) (RW LL) c := by
  haveI := freeOL LL
  haveI := finOL LL
  let o := Module.Free.chooseBasis ℤ_[l] ↥(OL LL)
  have h1 : ∀ j, ∃ z : ℤ_[l], cf (o.coord j) x = algebraMap ℤ_[l] (WCb l) z := fun j =>
    fixed_frob _ (by rw [← cf_map]; exact congrArg _ hx)
  choose z hz using h1
  refine ⟨∑ j, z j • o j, ?_⟩
  rw [cf_sum o x, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hz, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
end GlobalTheory.TorsionBoundCompare
