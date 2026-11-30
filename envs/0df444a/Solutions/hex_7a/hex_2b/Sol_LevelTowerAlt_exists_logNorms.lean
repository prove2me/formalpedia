-- Prove2me | solution 1 for LevelTowerAlt.exists_logNorms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:37:25.342403+00:00
-- url     : https://prove2.me/submissions/a7b85127-964a-49d0-b9f3-e975a30a2e87

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormulaStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Definitions.hex_9b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNormStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Theorems.hex_50.hex_19.Thm_LevelTowerAlt_exists_coord_lattice
import Theorems.hex_3d.hex_08.Thm_LevelTowerAlt_exists_local_frame
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6b.hex_31.Thm_GlobalTheory_T_logIdeal_support_finite
import Theorems.hex_2c.hex_fe.Thm_GlobalTheory_T_rat_product_formula
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_T_sum_logIdeal_eq_log_absNorm
import Theorems.hex_b2.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HermitianBundle_degree_eq_of_linearIndependent_05efcbd2008c
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_e3.hex_d0.Thm_PositivityTheory_Xgf_logIdeal_support_finite
import Theorems.hex_fe.hex_3c.Thm_PositivityTheory_Xgf_rat_product_formula
import Theorems.hex_46.hex_5f.Thm_PositivityTheory_Xgf_sum_logIdeal_eq_log_absNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


section
noncomputable section
namespace LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GroundTheory.Heights₂.Heights
section Local
variable {L : Type} [Field L] [NumberField L]
end Local
private theorem exists_logNorms_lemma {L : Type} [Field L] [NumberField L] (B : HermitianBundle.{0} L)
    (σ : L →+* ℂ) {n : ℕ} (x : Fin n → B.carrier) :
    Real.log (gramDet B.metric σ x) = Real.log ‖B.gramDet σ x‖ := by
  have heq : B.gramDet σ x = (Matrix.gram ℂ fun i => fibreVec B.metric σ (x i)).det := by
    unfold HermitianBundle.gramDet
    congr 1
  have hnn := (Matrix.posSemidef_gram ℂ (fun i => fibreVec B.metric σ (x i))).det_nonneg
  obtain ⟨r, hr, hz⟩ := RCLike.nonneg_iff_exists_ofReal.1 hnn
  unfold gramDet
  rw [heq, ← hz]
  simp [RCLike.norm_ofReal, abs_of_nonneg hr]
private theorem exists_logNorms_lemma_2 {L : Type} [Field L] [NumberField L] (B : HermitianBundle.{0} L)
    (F : Submodule (𝓞 L) B.carrier) {n : ℕ} (x : Fin n → B.carrier) (hx : ∀ i, x i ∈ F)
    (hli : LinearIndependent (𝓞 L) x) (hn : B.rank F = n) :
    ∃ c : 𝓞 L, c ≠ 0 ∧ ∀ z ∈ F, c • z ∈ Submodule.span (𝓞 L) (Set.range x) := by
  let s : Fin n → F := fun i => ⟨x i, hx i⟩
  have hsli : LinearIndependent (𝓞 L) s := LinearIndependent.of_comp F.subtype hli
  let S := Submodule.span (𝓞 L) (Set.range s)
  have hF : Module.rank (𝓞 L) F = n := by
    rw [← hn, HermitianBundle.rank]
    exact (Cardinal.cast_toNat_of_lt_aleph0 (Module.rank_lt_aleph0 _ _)).symm
  have hS : Module.rank (𝓞 L) S = n := by
    rw [rank_span hsli, Cardinal.mk_range_eq s hsli.injective, Cardinal.mk_fin]
  have hQ := rank_quotient_add_rank_of_isDomain S
  rw [hS, hF] at hQ
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.1 (Module.rank_lt_aleph0 (𝓞 L) (F ⧸ S))
  rw [hk] at hQ
  have hk0 : k = 0 := by
    have : ((k + n : ℕ) : Cardinal) = (n : Cardinal) := by rw [Nat.cast_add]; exact hQ
    have := Nat.cast_injective this
    omega
  have hr : Module.rank (𝓞 L) (F ⧸ S) = 0 := by rw [hk, hk0, Nat.cast_zero]
  have htor := rank_eq_zero_iff.1 hr
  choose a ha0 hav using htor
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := 𝓞 L) (M := F ⧸ S)
  refine ⟨∏ i, a (g i), Finset.prod_ne_zero_iff.2 fun i _ => ha0 _, fun z hz => ?_⟩
  have key : ∀ q : F ⧸ S, (∏ i, a (g i)) • q = 0 := by
    intro q
    have hq : q ∈ Submodule.span (𝓞 L) (Set.range g) := hg ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun i => a (g i)) (Finset.mem_univ i)
      rw [hd, mul_comm, mul_smul, hav, smul_zero]
    | zero => exact smul_zero _
    | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
    | smul r y _ hy => rw [smul_comm, hy, smul_zero]
  have h1 := key (Submodule.Quotient.mk ⟨z, hz⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
  have h2 := Submodule.mem_map_of_mem (f := F.subtype) h1
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact h2
end LevelTowerAlt
end
end

set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GroundTheory.Heights₂.Heights
namespace LevelTowerAlt
theorem _root_.solution {L : Type} [Field L] [NumberField L] (B : HermitianBundle.{0} L)
    (F : Submodule (𝓞 L) B.carrier) {n : ℕ} (x : Fin n → B.carrier) (hx : ∀ i, x i ∈ F)
    (hli : LinearIndependent (𝓞 L) x) (hn : B.rank F = n) :
    ∃ N : Fl.LogNorms L, N.IsAdelic ∧ N.deg = B.normDegree F ∧ (∀ σ, N.inf σ = Real.log ‖B.gramDet σ x‖ / 2) ∧
      ∀ (p : Nat.Primes) (j : L →+* ℂ_[p]), ∃ (y : Fin n → B.carrier) (s : 𝓞 L) (T : Matrix (Fin n) (Fin n) (𝓞 L)),
        (∀ k, y k ∈ F) ∧ LinearIndependent (𝓞 L) y ∧
        (∀ z ∈ F, ∃ u : 𝓞 L, ‖j (u : L)‖ = 1 ∧ u • z ∈ Submodule.span (𝓞 L) (Set.range y)) ∧ ‖j (s : L)‖ = 1 ∧
        (∀ i, s • x i = ∑ k, T i k • y k) ∧ T.det ≠ 0 ∧ N.fin p j = Real.log ‖j ((T.det : 𝓞 L) : L)‖ := by
  obtain ⟨c, hc, hF⟩ := exists_logNorms_lemma_2 B F x hx hli hn
  obtain ⟨E, hE, hD, hidx⟩ := exists_coord_lattice F x hx hli c hc hF
  have hcn : Ideal.span {c ^ n} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ hc
  let N : Fl.LogNorms L := ⟨fun σ => Real.log ‖B.gramDet σ x‖ / 2,
    fun p j => logIdeal (j.comp (algebraMap (𝓞 L) L)) (Ideal.span {c ^ n}) -
      logIdeal (j.comp (algebraMap (𝓞 L) L)) (detIdeal E)⟩
  set idx := (Submodule.span (𝓞 L) (Set.range x)).toAddSubgroup.relIndex F.toAddSubgroup with hidx_def
  have hprod : Ideal.absNorm (Ideal.span {c ^ n}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact hcn
  rw [hidx] at hprod
  have hi0 : idx ≠ 0 := left_ne_zero_of_mul hprod
  have hd0 : Ideal.absNorm (detIdeal E) ≠ 0 := right_ne_zero_of_mul hprod
  have hfs : N.finSum = fun p : Nat.Primes => Real.log ‖((idx : ℚ) : ℂ_[p])‖ := by
    funext p
    have e1 := GlobalTheory.T.sum_logIdeal_eq_log_absNorm L _ hcn p
    have e2 := GlobalTheory.T.sum_logIdeal_eq_log_absNorm L _ hD p
    have hne1 : ‖((idx : ℕ) : ℂ_[p])‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hi0)
    have hne2 : ‖((Ideal.absNorm (detIdeal E) : ℕ) : ℂ_[p])‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hd0)
    show ∑ j : L →+* ℂ_[p], (logIdeal (j.comp (algebraMap (𝓞 L) L)) (Ideal.span {c ^ n}) -
      logIdeal (j.comp (algebraMap (𝓞 L) L)) (detIdeal E)) = _
    rw [Finset.sum_sub_distrib, e1, e2, hidx, Nat.cast_mul, norm_mul, Real.log_mul hne1 hne2, Rat.cast_natCast]
    ring
  have hpf := (GlobalTheory.T.rat_product_formula (idx : ℚ) (Nat.cast_ne_zero.2 hi0)).2
  let s : Fin n → F := fun i => ⟨x i, hx i⟩
  have hsli : LinearIndependent (𝓞 L) s := LinearIndependent.of_comp F.subtype hli
  have hsub : (Submodule.span (𝓞 L) (Set.range s)).toAddSubgroup =
      (Submodule.span (𝓞 L) (Set.range x)).toAddSubgroup.addSubgroupOf F.toAddSubgroup := by
    ext ⟨z, hz⟩
    rw [AddSubgroup.mem_addSubgroupOf]
    simp only [Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun, Subtype.ext_iff, Submodule.coe_sum, Submodule.coe_smul, s]
  have hcard : Nat.card (F ⧸ Submodule.span (𝓞 L) (Set.range s)) = idx := by
    rw [hidx_def, AddSubgroup.relIndex, AddSubgroup.index, ← hsub]
    rfl
  have hdeg := HermitianBundle.degree_eq_of_linearIndependent B F hsli (by rw [Fintype.card_fin, hn])
  refine ⟨N, ?_, ?_, fun σ => rfl, fun p j => ?_⟩
  · refine ((GlobalTheory.T.logIdeal_support_finite L _ hcn).union (GlobalTheory.T.logIdeal_support_finite L _ hD)).subset ?_
    rintro p ⟨j, hj⟩
    by_contra hc'
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_not] at hc'
    exact hj (by show _ - _ = (0 : ℝ); rw [hc'.1, hc'.2, sub_zero])
  · unfold Fl.LogNorms.deg HermitianBundle.normDegree
    rw [hfs, hdeg, hcard]
    simp only [exists_logNorms_lemma]
    have hq : ‖((idx : ℚ) : ℂ)‖ = (idx : ℝ) := by simp
    rw [hq] at hpf
    have hsum : ∑ σ : L →+* ℂ, N.inf σ = (∑ σ : L →+* ℂ, Real.log ‖B.gramDet σ x‖) / 2 := by
      rw [Finset.sum_div]
    rw [hsum]
    congr 1
    linarith
  · obtain ⟨y, s', T, h1, h2, h3, h4, h5, h6, h7⟩ := exists_local_frame F x hx hli c hc hF E hE hD p j
    exact ⟨y, s', T, h1, h2, h3, h4, h5, h6, h7⟩
end LevelTowerAlt
