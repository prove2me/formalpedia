-- Prove2me | solution 1 for GlobalTheory.SenMult.senLat_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:10:41.275674+00:00
-- url     : https://prove2.me/submissions/e1fa27e8-562b-4e00-b9d3-78ce748d673b

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_cf.hex_8a.Thm_GlobalTheory_NB_LT_exists_algEquiv_X_add_C
import Theorems.hex_06.hex_4f.Thm_GlobalTheory_Per_DdREqDcris_map_Dcris_eq_DdR
import Theorems.hex_49.hex_9e.Thm_GlobalTheory_SenLines_exists_qFrame_of_card
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_SenLines_finrank_lattice
import Theorems.hex_54.hex_11.Thm_GlobalTheory_SenMult_senLat_of_tie
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_TorsionCard_card_torsion_mul_finrank
import Theorems.hex_50.hex_5a.Thm_GlobalTheory_WachFree_wach_free
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_WachTie_exists_invariant_basis
import Theorems.hex_2c.hex_65.Thm_GlobalTheory_exists_cyclotomicChar_padicInt_units
import Theorems.hex_bc.hex_0f.Thm_GlobalTheory_exists_isPt_primitiveRoot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
open Formalism.MainNotions
set_option maxHeartbeats 1000000
theorem solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (hT : LocTied l P AI)
    {H : LocHW l P} {E : LocFon l P AI H} (C : LocCmpT l P AI H E) {K LL : FinExt l} (hA : CaseA K LL)
    (Pt : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥LL.1 → (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → Prop)
    (hPt : ∀ i ζ τ, H.IsPt hA.2.2 i ζ τ → Pt i ζ (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ))
    (h4 : DeltaInvariantLattices.P4W (H.W K 1 LL hA.2.2) Pt) : tableLineDegreeTwo.SenLat (H.W K 1 LL hA.2.2) := by
  have hp := P.PD_p K
  have hs := H.W_s K 1 LL hA.2.2
  have hbij : Function.Bijective (algebraMap ↥(K0 K) ↥K.1) :=
    ⟨(algebraMap ↥(K0 K) ↥K.1).injective, fun x => ⟨⟨x.1, x.2, hA.1 x.2⟩, rfl⟩⟩
  obtain ⟨hdvr, -, hl⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  have hc := GlobalTheory.TorsionCard.card_torsion_mul_finrank P K LL (H.W K 1 LL hA.2.2) hA.2.1 hA.2.2.2.2.1
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap.2 hbij, mul_one] at hc
  have hcard : IsUnit ((H.W K 1 LL hA.2.2).DelF.card : ↥(OL LL)) := by
    have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (l : ↥(OL LL))
    rw [hc, Nat.cast_sub (Fact.out : l.Prime).one_le, Nat.cast_one, ← IsUnit.neg_iff, neg_sub]
    exact h1.resolve_left hl
  obtain ⟨χ, hχ, hχ1⟩ := GlobalTheory.exists_cyclotomicChar_padicInt_units P K LL (H.W K 1 LL hA.2.2)
  obtain ⟨_, _, hu⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨σ, hσ⟩ := GlobalTheory.NB.LT.exists_algEquiv_X_add_C (IsLocalRing.maximalIdeal ↥(OL LL)) (l : ↥(OL LL)) hu
  obtain ⟨J, hJ⟩ := exists_qFrame_of_card (H.W K 1 LL hA.2.2) hp χ hχ hA.2.1 hc σ hσ _ (hχ1 hs).symm.dvd
  refine senLat_of_tie _ J (C.C K 1 LL hA.2.2).tie hs hbij.2 hJ Pt h4 (fun i τ hτ => ?_) (fun T hcr => ?_)
    fun T hcr τ => ?_
  · obtain ⟨ζ, τs, hpt, hζ⟩ := GlobalTheory.exists_isPt_primitiveRoot H hA.2.2 i
    have hτs : GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τs = τ := AlgHom.ext fun x => by
      obtain ⟨x, rfl⟩ := hbij.2 x
      exact (hpt.1 x _ rfl).trans (congrArg (fun f => f x) hτ).symm
    exact ⟨ζ, by rw [hp]; simpa using hζ, hτs ▸ hPt i ζ τs hpt⟩
  · obtain ⟨b₀⟩ := GlobalTheory.WachFree.wach_free P H K 1 LL hA.2.2 T hcr
    exact GlobalTheory.WachTie.exists_invariant_basis _ T hcard ⟨b₀.reindex (finCongr (finrank_lattice T.L))⟩
  · obtain ⟨h1, h2, -⟩ := (GlobalTheory.Per.DdREqDcris.map_Dcris_eq_DdR l P AI hT K LL hbij T.V T.ρ hcr).2 τ
    exact ⟨h1, h2⟩
