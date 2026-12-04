-- Prove2me | solution 1 for GlobalTheory.RepsCompare.suppSplitOff_of_splitOffBad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:25:58.210562+00:00
-- url     : https://prove2.me/submissions/980e85fd-9dde-49ed-bf16-33c7c5613e9d

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSplitPlaceOfSplitPl
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_RepsCompare_isSplitPl_iff
import Theorems.hex_cd.hex_fa.Thm_GlobalTheory_RepsCompare_exists_splitAt_of_isIdemAt
import Theorems.hex_19.hex_16.Thm_GlobalTheory_RepsCompare_finPart_sub_one
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem GlobalTheory.IdemPrime GlobalTheory.UnRep GlobalTheory.Member
variable {D : D7}
namespace GlobalTheory.RepsCompare
theorem _root_.solution (V : HSp D) (N : ℕ) (h : GA D V) (hs : FWT.SplitOffBad V N h) :
    SuppSplitOff V N (FWT.fin V h) := by
  classical
  obtain ⟨-, e, P, ⟨⟨es, hes, rfl⟩, -⟩, hN, hsupp⟩ := hs
  choose pv h1 h2 h3 using fun PP : P => exists_splitAt_of_isIdemAt (hes PP.1 PP.2)
  have hsum : ∑ PP ∈ P, es PP + cA D (∑ PP ∈ P, es PP) = fj D (∑ PP : P, singleV D.host.F (pv PP) 1) := by
    rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort P]
    exact Finset.sum_congr rfl fun PP _ => (h1 PP).2.2
  refine ⟨Finset.univ.image pv, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨PP, -, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨(isSplitPl_iff _).2 (h2 PP), fun hm => hN PP.1 PP.2 ?_⟩
    rwa [← h3, Ideal.mem_comap, map_natCast] at hm
  · have h0 : evalV D.host.F v (∑ PP : P, singleV D.host.F (pv PP) 1) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun PP _ => evalV_singleV_ne _ _ _ fun e =>
        hv (Finset.mem_image.2 ⟨PP, Finset.mem_univ _, e.symm⟩)
    generalize (∑ PP : P, singleV D.host.F (pv PP) 1) = α at hsum h0
    let π := Algebra.TensorProduct.map (evalV D.host.F v) (AlgHom.id D.host.F D.host.E)
    rw [← Matrix.map_one π (map_zero _) (map_one _)]
    ext i j
    have h4 := congrArg (finPart D) (hsupp i j)
    rw [hsum, RingHom.map_mul, finPart_sub_one] at h4
    have h5 : π (finPart D (fj D α)) = 0 := by
      show evalV D.host.F v α ⊗ₜ[D.host.F] (1 : D.host.E) = 0
      rw [h0, TensorProduct.zero_tmul]
    have h6 := congrArg π h4
    rw [map_mul, h5, zero_mul, Matrix.sub_apply, map_sub] at h6
    exact sub_eq_zero.1 h6.symm
end GlobalTheory.RepsCompare
