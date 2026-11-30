-- Prove2me | solution 1 for GlobalTheory.WachTie.exists_attached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:59:29.829739+00:00
-- url     : https://prove2.me/submissions/c28468a1-8f52-4aa4-91c2-3ac59b7ae3ba

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordApply
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfAlgHomEqMul
import Definitions.hex_27.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueAlgHomOfPadicLocalization
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_85.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordInjectiveRangeMem
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixGamma
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_2e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearMatrixComm
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulVecSmul
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Theorems.hex_98.hex_8a.Thm_GlobalTheory_WachTie_exists_eeTie
import Theorems.hex_b8.hex_6b.Thm_GlobalTheory_WachTie_exists_sysTie
import Theorems.hex_cf.hex_29.Thm_GlobalTheory_WachTie_exists_frTie
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_TorsionCard_card_torsion_mul_finrank
import Theorems.hex_50.hex_5a.Thm_GlobalTheory_WachFree_wach_free
import Theorems.hex_2c.hex_65.Thm_GlobalTheory_exists_cyclotomicChar_padicInt_units
import Theorems.hex_0f.hex_e9.Thm_GlobalTheory_exists_primitiveRoot_coeffRing_of_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr
open GlobalTheory GlobalTheory.WachTie
namespace GlobalTheory.WachTie
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) {K LL : FinExt l}
    (h : Good K 1 LL) (hl : l ≠ 2) (ξ : (↥(OL LL))⟦X⟧)
    (hξ : Associated ξ (X ^ (H.W K 1 LL h).DelF.card))
    (hinv : ∀ δ ∈ (H.W K 1 LL h).DelF, (H.W K 1 LL h).γ₀ δ ξ = ξ) :
    ∃ R j jE, j X = ξ ∧ R.e = Module.finrank ↥(K0 K) ↥K.1 ∧ Attached (H.W K 1 LL h) R j jE := by
  have hs := H.W_s K 1 LL h
  obtain ⟨_, _, hu⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨χ, hχ, hχ1⟩ := GlobalTheory.exists_cyclotomicChar_padicInt_units P K LL (H.W K 1 LL h)
  obtain ⟨R, j, rfl, h2, h4, h5⟩ := exists_frTie (H.W K 1 LL h) (P.PD_p K) χ hχ hl hu
    (GlobalTheory.exists_primitiveRoot_coeffRing_of_good K LL h) (hχ1 hs) ξ hξ hinv
  have h3 : R.e = Module.finrank ↥(K0 K) ↥K.1 := by
    have hes := R.es
    have hc := GlobalTheory.TorsionCard.card_torsion_mul_finrank P K LL (H.W K 1 LL h) hl h.2.2.1
    have h2l := (Fact.out : l.Prime).two_le
    rw [h2.2.2.2.2.2.1] at hes
    have h0 : (H.W K 1 LL h).DelF.card ≠ 0 := fun h0 => by rw [h0] at hes; omega
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0)
    rw [hc, mul_comm, hes]
  haveI := (P.PD K).finK₀
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨jE, hE⟩ := exists_eeTie (H.W K 1 LL h) (P.PD_p K) R j h2 h4
  exact ⟨R, j, jE, rfl, h3, h2, hE, h5, fun T hT =>
    exists_sysTie _ R j jE h2 hE hs (by rwa [P.PD_p]) h4 T hT (GlobalTheory.WachFree.wach_free P H K 1 LL h T hT)⟩
end GlobalTheory.WachTie
