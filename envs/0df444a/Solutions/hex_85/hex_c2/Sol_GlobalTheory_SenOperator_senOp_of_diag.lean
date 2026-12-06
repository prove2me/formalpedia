-- Prove2me | solution 1 for GlobalTheory.SenOperator.senOp_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:15:10.723892+00:00
-- url     : https://prove2.me/submissions/bc975231-7f5a-47ed-b265-20edba6af160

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
import Theorems.hex_3f.hex_d3.Thm_GlobalTheory_SenLines_exists_theta
import Theorems.hex_f0.hex_84.Thm_GlobalTheory_SenLines_theta_mem
import Theorems.hex_9a.hex_58.Thm_GlobalTheory_SenOperator_aeval_eq_zero_of_diagWith
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_SenOperator_aeval_intertwine
import Theorems.hex_90.hex_e8.Thm_GlobalTheory_SenOperator_charpoly_of_integral
import Theorems.hex_5a.hex_3c.Thm_GlobalTheory_SenOperator_exists_basis_quot
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_SenOperator_exists_glue
import Theorems.hex_d0.hex_c5.Thm_GlobalTheory_SenOperator_exists_of_mem_qN
import Theorems.hex_30.hex_3b.Thm_GlobalTheory_SenOperator_pr_apply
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
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
theorem senOp_at [CharZero LL] (hinj : Function.Injective (algebraMap O LL)) {g : W.Gam}
    {J : O⟦X⟧ →ₐ[O] O⟦X⟧} (hJ : QFrame W g J) (U : ZMod n → Multiset ℤ)
    (hD : ∀ i (j' : ℤ), 0 < j' → DiagQuot W T g 1 i 0 j' (eigMs LL PD.p (U i) 0 0 j'))
    (c : ℤ → O) (hc : IsC PD LL c) :
    ∃ ν : Module.End O ↥(W.NΔ T), (∀ y : ↥(W.NΔ T), W.γD T g y - y = W.π₀ • ((ν y : ↥(W.NΔ T)) : W.DD T)) ∧
    (∀ (i : ZMod n) (s : ℕ) (y : ↥(W.NΔ T)), ∃ z ∈ W.N T, (letE i : LetA O n) •
      ((Polynomial.aeval ν (∏ m ∈ ((Finset.range s) ×ˢ (U i).toFinset).image (fun p => (p.1 : ℤ) - p.2),
        (Polynomial.X - Polynomial.C (c m))) y : ↥(W.NΔ T)) : W.DD T) = (W.π₀ + (PD.p : LetA O n)) ^ s • z) ∧
    ∀ (m : ℕ) (b : Fin m → ↥(W.NΔ T)), LinearIndependent (LetA O n) (fun j => (b j : W.DD T)) →
      W.N T = Submodule.span (LetA O n) (Set.range fun j => (b j : W.DD T)) →
      ∀ i : ZMod n, ∃ A : Matrix (Fin m) (Fin m) O,
        A.charpoly = ((U i).map fun u => Polynomial.X - Polynomial.C (c (-u))).prod ∧
        ∀ j, ∃ z ∈ W.N T, (letE i : LetA O n) • (((ν (b j) - ∑ j', A j' j • b j' : ↥(W.NΔ T))) : W.DD T) =
          (W.π₀ + (PD.p : LetA O n)) • z := by
  have hcc : ∀ a, algebraMap O LL (c a) = ((cc PD.p a : ℚ) : LL) := fun a => by
    have h0 : (PD.p : LL) ≠ 0 := Nat.cast_ne_zero.2 PD.hp.ne_zero
    have h1 := hc a
    simp only [cc]
    push_cast
    rw [eq_div_iff (neg_ne_zero.2 h0)]
    linear_combination -h1
  choose nb hnb using fun i => (hD i 1 one_pos).2.2.2.2.1
  obtain ⟨ν, hν, hpr⟩ := exists_glue W T g nb hnb
  refine ⟨ν, hν, fun i s y => ?_, fun m b hli hsp i => ?_⟩
  · rw [← pr_apply]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact exists_of_mem_qN W T i 0 (Subtype.property _)
    obtain ⟨-, hfree, -, -, -, hall⟩ := hD i s (by exact_mod_cast hs)
    obtain ⟨hst, hd⟩ := hall _ (hnb i)
    refine exists_of_mem_qN W T i s ?_
    rw [aeval_intertwine _ _ _ (hpr i)]
    refine (Submodule.Quotient.mk_eq_zero ((qN W T i s).submoduleOf (qN W T i 0))).1 ?_
    rw [← Submodule.mkQ_apply, aeval_intertwine (Submodule.mkQ _) (nb i) (Submodule.mapQ _ _ (nb i) hst) (fun _ => rfl),
      aeval_eq_zero_of_diagWith hinj _ _ hd, LinearMap.zero_apply]
    intro x hx
    obtain ⟨u, hu, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hj0, hj1⟩ := Finset.mem_Ico.1 (Finset.mem_def.2 hj)
    rw [map_prod]
    refine Finset.prod_eq_zero (i := j - (u - 0)) (Finset.mem_image.2 ⟨(j.toNat, u), Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Multiset.mem_toFinset.2 hu⟩, by simp only; omega⟩) ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hcc, sub_self]
  · obtain ⟨-, hfree, hfin, -, -, hall⟩ := hD i 1 one_pos
    obtain ⟨hst, hd⟩ := hall _ (hnb i)
    obtain ⟨Qu, hQ⟩ : IsUnit (algebraMap (LetA O n) W.EE (qΔ W)) := hJ.2.2.2.2.2.2
    let b' : Module.Basis (Fin m) (LetA O n) ↥(W.N T) :=
      (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp.symm)
    have hb' : ∀ k, (b' k : W.DD T) = b k := fun k => by simp [b']
    have hb : ∀ k, (b' k : W.DD T) ∈ W.NΔ T := fun k => by rw [hb']; exact (b k).2
    obtain ⟨θ, hθ⟩ := exists_theta W T J b' i hJ hb Qu hQ 0
    obtain ⟨β, hβ⟩ := exists_basis_quot ((qN W T i 1).submoduleOf (qN W T i 0)) θ fun d => by
      have := theta_mem W T J b' i hJ hb Qu hQ zero_le_one d
      rw [← hθ] at this
      exact Iff.trans this (by simp)
    have hβ' : ∀ j, β j = Submodule.Quotient.mk (pr W T i (b j)) := fun j => by
      rw [hβ]
      congr 1
      apply Subtype.ext
      rw [hθ, zpow_zero, one_smul, th_apply, Finset.sum_eq_single j (fun k _ hk => by
        simp [Pi.single_eq_of_ne hk]) (by simp), pr_apply, hb', Pi.single_eq_same, map_one, letE]
    refine ⟨LinearMap.toMatrix β β (Submodule.mapQ _ _ (nb i) hst), ?_, fun j => ?_⟩
    · have e1 : eigMs LL PD.p (U i) 0 0 1 = ((U i).map fun x => c (-x)).map (algebraMap O LL) := by
        rw [eigMs, show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Multiset.map_map, ← Multiset.bind_singleton]
        refine Multiset.bind_congr fun x _ => ?_
        simp only [Finset.singleton_val, Multiset.map_singleton, Function.comp, hcc, sub_zero, zero_sub]
      rw [e1] at hd
      rw [LinearMap.charpoly_toMatrix, charpoly_of_integral hinj _ _ hd, Multiset.map_map]
      rfl
    · rw [← pr_apply, ← pow_one (W.π₀ + (PD.p : LetA O n))]
      refine exists_of_mem_qN W T i 1 ?_
      rw [Nat.cast_one, ← Submodule.subtype_apply, ← Submodule.mem_comap]
      refine (Submodule.Quotient.mk_eq_zero ((qN W T i 1).submoduleOf (qN W T i 0))).1 ?_
      rw [← Submodule.mkQ_apply, map_sub, map_sub, hpr, map_sum, map_sum, sub_eq_zero]
      simp only [map_smul, Submodule.mkQ_apply, ← hβ', LinearMap.toMatrix_apply]
      rw [β.sum_repr, hβ']
      rfl
end Generic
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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
omit T
theorem solution [CharZero LL] (hinj : Function.Injective (algebraMap O LL))
    (h : ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ), CrysWith PD W.emb T.ρ U → ∀ g : W.Gam,
      (W.χΓ g : O) = 1 + (PD.p : O) → (∃ J, QFrame W g J) ∧
        ∀ i (j' : ℤ), 0 < j' → DiagQuot W T g 1 i 0 j' (eigMs LL PD.p (U i) 0 0 j')) : SenOp W := by
  intro T U hcr g hg c hc
  obtain ⟨⟨J, hJ⟩, hD⟩ := h T U hcr g hg
  exact senOp_at W T hinj hJ U hD c hc
