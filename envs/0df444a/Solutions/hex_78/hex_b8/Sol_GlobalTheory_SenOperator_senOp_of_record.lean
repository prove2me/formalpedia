-- Prove2me | solution 1 for GlobalTheory.SenOperator.senOp_of_record
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:24:57.219885+00:00
-- url     : https://prove2.me/submissions/b055f6ff-dcf6-49eb-91ef-cb8e79d8743b

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_28.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramifiedStatement
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevelStatement
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinesAtOfLatticeAtLevels
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_56.hex_8d.Thm_GlobalTheory_SenLines_coords_of_lines
import Theorems.hex_4a.hex_48.Thm_GlobalTheory_SenLines_exists_qFrame
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_SenLines_finrank_lattice
import Theorems.hex_28.hex_9b.Thm_GlobalTheory_SenLines_senPair
import Theorems.hex_ba.hex_86.Thm_GlobalTheory_SenOperator_linesAt_of_record
import Theorems.hex_85.hex_c2.Thm_GlobalTheory_SenOperator_senOp_of_diag
import Theorems.hex_50.hex_5a.Thm_GlobalTheory_WachFree_wach_free
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_WachTie_exists_invariant_basis
import Theorems.hex_68.hex_82.Thm_P2M_GlobalTheory_SenLines_tie___e2399f0122a5
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
set_option maxHeartbeats 1000000
theorem senOp_of_lines {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P}
    {E : LocFon l P AI H} (C : LocCmpT l P AI H E) {K LL : FinExt l} (hA : CaseA K LL)
    (hL : ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ),
      CrysWith (P.PD K) (H.W K 1 LL hA.2.2).emb T.ρ U → ∀ i,
      ∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l ∧ LinesAt (H.W K 1 LL hA.2.2) T i ζ (U i)) :
    SenOp (H.W K 1 LL hA.2.2) := by
  have hinj : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) := Subtype.val_injective
  refine senOp_of_diag _ hinj fun T U hcr g hg => ?_
  have hp := P.PD_p K
  obtain ⟨hdvr, -, hl⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨hcard, J, hJ⟩ := GlobalTheory.SenLines.exists_qFrame P K LL (H.W K 1 LL hA.2.2) g hA (by rw [hg, hp])
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  have hχ : algebraMap ↥(OL LL) ↥LL.1 ((H.W K 1 LL hA.2.2).χΓ g : ↥(OL LL)) = 1 + ((P.PD K).p : ↥LL.1) := by
    rw [hg, map_add, map_one, map_natCast]
  have hl' : ¬ IsUnit (((P.PD K).p : ℕ) : ↥(OL LL)) := hp.symm ▸ hl
  obtain ⟨b₀⟩ := GlobalTheory.WachFree.wach_free P H K 1 LL hA.2.2 T hcr.1
  obtain ⟨b, hb⟩ := GlobalTheory.WachTie.exists_invariant_basis _ T hcard ⟨b₀.reindex (finCongr (finrank_lattice T.L))⟩
  refine ⟨⟨J, hJ⟩, fun i j' hj => ?_⟩
  obtain ⟨ζ, hζ, hlines⟩ := hL T U hcr i
  have hζ' : IsPrimitiveRoot ζ (P.PD K).p := hp.symm ▸ hζ
  obtain ⟨hρ, hγ⟩ := tie_γ _ (C.C K 1 LL hA.2.2).tie hχ hζ'
  exact (senPair _ T J i hinj hl' hJ b hb ζ hζ' (hρ i) _ (coords_of_lines _ T i g ζ _ hlines (hγ T hcr.1 i))
    1 1 (by simp) (by simp) 0 1 (by simp)).1 0 j' hj
end GlobalTheory.SenOperator
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL), GlobalTheory.WachUse.SenOp ((HW l).W K 1 LL hA.2.2) := by
  exact fun D HW F Cm l _ _ _ hA => senOp_of_lines (Cm l) hA (linesAt_of_record D HW F Cm l hA)
