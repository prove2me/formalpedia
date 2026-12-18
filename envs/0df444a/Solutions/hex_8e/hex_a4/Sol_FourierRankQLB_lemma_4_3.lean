-- Prove2me | solution 1 for FourierRankQLB.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:59:28.081621+00:00
-- url     : https://prove2.me/submissions/ea97900d-d320-431f-b502-3e718f2cfb7b

import Mathlib
import Definitions.hex_c8.hex_b4.Def_FourierRankQLB_hardOracle
import Definitions.hex_1c.hex_84.Def_FourierRankQLB_HasFourierRankCost
import Definitions.hex_ec.hex_06.Def_FourierRankQLB_Ar
import Definitions.hex_26.hex_8d.Def_FourierRankQLB_QueryCircuit_finalState
import Theorems.hex_71.hex_49.Thm_FourierRankQLB_lemma_4_2
import Theorems.hex_13.hex_8d.Thm_FourierRankQLB_theorem_3_3

open MeasureTheory Filter Matrix
open scoped Topology

open FourierRankQLB

namespace L43Aux

section General

variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma memLp_smul_bdd (g : Od m → ℂ) (hg : Measurable g) (hgb : ∀ Q, ‖g Q‖ ≤ 1)
    (Ψ : Lp H 2 (haarO m)) : MemLp (fun Q => g Q • Ψ Q) 2 (haarO m) := by
  refine (Lp.memLp Ψ).of_le (hg.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Ψ)) ?_
  refine ae_of_all _ fun Q => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hgb Q)

/-- multiplication by a measurable scalar function bounded by one -/
noncomputable def mulLp (g : Od m → ℂ) (hg : Measurable g) (hgb : ∀ Q, ‖g Q‖ ≤ 1) :
    Lp H 2 (haarO m) →L[ℂ] Lp H 2 (haarO m) :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => (memLp_smul_bdd g hg hgb Ψ).toLp _
      map_add' := fun Ψ Φ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb (Ψ + Φ)),
          Lp.coeFn_add ((memLp_smul_bdd g hg hgb Ψ).toLp _) ((memLp_smul_bdd g hg hgb Φ).toLp _),
          MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Ψ), MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Φ),
          Lp.coeFn_add Ψ Φ] with Q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [h5, Pi.add_apply, smul_add]
      map_smul' := fun c Ψ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb (c • Ψ)),
          Lp.coeFn_smul c ((memLp_smul_bdd g hg hgb Ψ).toLp _),
          MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Ψ), Lp.coeFn_smul c Ψ] with Q h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        simp only [h4, Pi.smul_apply]
        rw [smul_comm] }
    1 (fun Ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp, Lp.norm_def]
      apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top Ψ)
      apply eLpNorm_mono
      intro Q
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hgb Q))

lemma coeFn_mulLp (g : Od m → ℂ) (hg : Measurable g) (hgb : ∀ Q, ‖g Q‖ ≤ 1)
    (Ψ : Lp H 2 (haarO m)) : (mulLp g hg hgb Ψ : Od m → H) =ᵐ[haarO m] fun Q => g Q • Ψ Q := by
  unfold mulLp
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma VH_mono {r r' : ℕ} (h : r ≤ r') : VH m r H ≤ VH m r' H := by
  unfold VH
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro f ⟨Ξ, ξ, hΞ, hf⟩
  exact ⟨Ξ, ξ, hΞ.trans h, hf⟩

lemma gen_mem_VH {r : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℝ) (ξ : H) (hΞ : Ξ.rank ≤ r)
    (f : Lp H 2 (haarO m)) (hf : f =ᵐ[haarO m] fun Q => chi Ξ Q • ξ) : f ∈ VH m r H :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Ξ, ξ, hΞ, hf⟩)

lemma VH_map_le {r r' : ℕ} (L : Lp H 2 (haarO m) →L[ℂ] Lp H 2 (haarO m))
    (hL : ∀ (Ξ : Matrix (Fin m) (Fin m) ℝ) (ξ : H) (f : Lp H 2 (haarO m)), Ξ.rank ≤ r →
      f =ᵐ[haarO m] (fun Q => chi Ξ Q • ξ) → L f ∈ VH m r' H) :
    ∀ Ψ ∈ VH m r H, L Ψ ∈ VH m r' H := by
  intro Ψ hΨ
  have h1 : Submodule.span ℂ {f : Lp H 2 (haarO m) | ∃ (Ξ : Matrix (Fin m) (Fin m) ℝ) (ξ : H),
      Ξ.rank ≤ r ∧ f =ᵐ[haarO m] fun Q => chi Ξ Q • ξ} ≤ (VH m r' H).comap (L : Lp H 2 (haarO m) →ₗ[ℂ] Lp H 2 (haarO m)) := by
    rw [Submodule.span_le]
    rintro f ⟨Ξ, ξ, hΞ, hf⟩
    exact hL Ξ ξ f hΞ hf
  have h2 := Submodule.topologicalClosure_minimal _ h1
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
  exact h2 hΨ

lemma VH_compLp {r : ℕ} (D : H →L[ℂ] H) : ∀ Ψ ∈ VH m r H, D.compLpL 2 (haarO m) Ψ ∈ VH m r H := by
  refine VH_map_le _ fun Ξ ξ f hΞ hf => gen_mem_VH Ξ (D ξ) hΞ _ ?_
  filter_upwards [D.coeFn_compLpL (p := 2) (μ := haarO m) f, hf] with Q h1 h2
  rw [h1, h2, map_smul]

lemma chi_mul (Ξ Ξ' : Matrix (Fin m) (Fin m) ℝ) (Q : Od m) :
    chi Ξ' Q * chi Ξ Q = chi (Ξ + Ξ') Q := by
  unfold chi
  rw [← Complex.exp_add]
  congr 1
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  push_cast; ring

lemma norm_chi (Ξ : Matrix (Fin m) (Fin m) ℝ) (Q : Od m) : ‖chi Ξ Q‖ = 1 := by
  unfold chi
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma chi_continuous (Ξ : Matrix (Fin m) (Fin m) ℝ) : Continuous (chi Ξ) := by
  unfold chi
  have h2 : Continuous fun Q : Od m => (Ξᵀ * (Q : Matrix (Fin m) (Fin m) ℝ)).trace :=
    (continuous_const.matrix_mul continuous_subtype_val).matrix_trace
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h2))

lemma rank_add_le' (A B : Matrix (Fin m) (Fin m) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank ℝ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule ℝ (Fin m → ℝ)) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma VH_mulChi {r : ℕ} (Ξ' : Matrix (Fin m) (Fin m) ℝ) (hΞ' : Ξ'.rank ≤ 1) :
    ∀ Ψ ∈ VH m r H, mulLp (chi Ξ') (chi_continuous Ξ').measurable (fun Q => (norm_chi Ξ' Q).le) Ψ
      ∈ VH m (r + 1) H := by
  refine VH_map_le _ fun Ξ ξ f hΞ hf => gen_mem_VH (Ξ + Ξ') ξ ?_ _ ?_
  · exact (rank_add_le' Ξ Ξ').trans (Nat.add_le_add hΞ hΞ')
  · filter_upwards [coeFn_mulLp (chi Ξ') (chi_continuous Ξ').measurable
      (fun Q => (norm_chi Ξ' Q).le) f, hf] with Q h1 h2
    rw [h1, h2, smul_smul, chi_mul]

/-- bounded pointwise convergence of multipliers gives `L²` convergence -/
lemma tendsto_mulLp (p : ℕ → Od m → ℂ) (hp : ∀ a, Measurable (p a)) (hpb : ∀ a Q, ‖p a Q‖ ≤ 1)
    (φ : Od m → ℂ) (hφ : Measurable φ) (hφb : ∀ Q, ‖φ Q‖ ≤ 1)
    (hlim : ∀ᵐ Q ∂haarO m, Tendsto (fun a => p a Q) atTop (𝓝 (φ Q))) (Ψ : Lp H 2 (haarO m)) :
    Tendsto (fun a => mulLp (p a) (hp a) (hpb a) Ψ) atTop (𝓝 (mulLp φ hφ hφb Ψ)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hcongr : ∀ a, eLpNorm (⇑(mulLp (p a) (hp a) (hpb a) Ψ) - ⇑(mulLp φ hφ hφb Ψ)) 2 (haarO m)
      = eLpNorm (fun Q => (p a Q - φ Q) • Ψ Q) 2 (haarO m) := by
    intro a
    apply eLpNorm_congr_ae
    filter_upwards [coeFn_mulLp (p a) (hp a) (hpb a) Ψ, coeFn_mulLp φ hφ hφb Ψ] with Q h1 h2
    rw [Pi.sub_apply, h1, h2, sub_smul]
  simp_rw [hcongr]
  -- dominated convergence for the lintegral
  have hΨm : MemLp (fun Q => Ψ Q) 2 (haarO m) := Lp.memLp Ψ
  have hfin : ∫⁻ Q, ‖Ψ Q‖ₑ ^ (2 : ℝ) ∂haarO m ≠ ⊤ := by
    have := hΨm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at this
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at this
    intro htop
    rw [htop] at this
    simp at this
  have hF : Tendsto (fun a => ∫⁻ Q, ‖(p a Q - φ Q) • Ψ Q‖ₑ ^ (2 : ℝ) ∂haarO m) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := haarO m)
      (F := fun a Q => ‖(p a Q - φ Q) • Ψ Q‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun Q => (2 : ENNReal) ^ (2 : ℝ) * ‖Ψ Q‖ₑ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · simpa using this
    · intro a
      have : AEStronglyMeasurable (fun Q => (p a Q - φ Q) • Ψ Q) (haarO m) :=
        (((hp a).sub hφ).aestronglyMeasurable).smul (Lp.aestronglyMeasurable Ψ)
      exact (this.enorm.pow_const _)
    · intro a
      refine ae_of_all _ fun Q => ?_
      simp only
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [enorm_smul]
      gcongr
      calc ‖p a Q - φ Q‖ₑ ≤ ‖p a Q‖ₑ + ‖φ Q‖ₑ := enorm_sub_le
        _ ≤ 1 + 1 := by
          gcongr
          · exact by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hpb a Q)
          · exact by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hφb Q)
        _ = 2 := by norm_num
    · rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp) hfin
    · filter_upwards [hlim] with Q hQ
      have h1 : Tendsto (fun a => (p a Q - φ Q) • Ψ Q) atTop (𝓝 ((φ Q - φ Q) • Ψ Q)) :=
        ((hQ.sub tendsto_const_nhds).smul tendsto_const_nhds)
      rw [sub_self, zero_smul] at h1
      have h2 := (continuous_enorm.tendsto 0).comp h1
      rw [enorm_zero] at h2
      have h3 := (ENNReal.continuous_rpow_const (y := 2)).tendsto 0 |>.comp h2
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      exact h3
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num), h2]
  have h4 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hF
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  exact h4

lemma Lp_coeFn_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {p : ENNReal} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, Pi.add_apply, h2]

lemma phase_measurable {d : ℕ} (q : Fin d → ℝ) (τ : ℝ) : Measurable (phase q τ) := by
  unfold phase
  have hc : Continuous fun Q : Od d => q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) :=
    continuous_const.dotProduct (continuous_subtype_val.matrix_mulVec continuous_const)
  exact Measurable.ite (measurableSet_le hc.measurable measurable_const)
    measurable_const measurable_const

lemma norm_phase_le {d : ℕ} (q : Fin d → ℝ) (τ : ℝ) (Q : Od d) : ‖phase q τ Q‖ ≤ 1 := by
  unfold phase; split_ifs <;> simp

lemma rank_smul_vecMulVec_le {d : ℕ} (q : Fin d → ℝ) (t : ℝ) : (t • vecMulVec q q).rank ≤ 1 := by
  have : t • vecMulVec q q = vecMulVec (t • q) q := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [this]; exact Matrix.rank_vecMulVec_le _ _

/-- multiplication by a membership phase raises the Fourier rank by at most one -/
lemma VH_mul_phase {r : ℕ} (hm : 2 ≤ m) (hev : Even m) (q : Fin m → ℝ) (τ : ℝ) :
    ∀ Ψ ∈ VH m r H, mulLp (phase q τ) (phase_measurable q τ) (norm_phase_le q τ) Ψ
      ∈ VH m (r + 1) H := by
  intro Ψ hΨ
  obtain ⟨-, c, t, p, -, hp2, hpb, hpl, -⟩ := lemma_4_2 hm hev q τ
  have hpeq : ∀ a, p a = fun Q => ∑ j ∈ Finset.Icc (-(a : ℤ)) a,
      c a j * chi (t a j • vecMulVec q q) Q := fun a => funext (hp2 a)
  have hpm : ∀ a, Measurable (p a) := fun a => by
    rw [hpeq a]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (chi_continuous _)).measurable
  have hmem : ∀ a, mulLp (p a) (hpm a) (hpb a) Ψ ∈ VH m (r + 1) H := by
    intro a
    have heq : mulLp (p a) (hpm a) (hpb a) Ψ = ∑ j ∈ Finset.Icc (-(a : ℤ)) a,
        c a j • mulLp (chi (t a j • vecMulVec q q)) (chi_continuous _).measurable
          (fun Q => (norm_chi _ Q).le) Ψ := by
      refine Lp.ext ?_
      have hall : ∀ᵐ Q ∂haarO m, ∀ j : ℤ,
          (mulLp (chi (t a j • vecMulVec q q)) (chi_continuous _).measurable
            (fun Q => (norm_chi _ Q).le) Ψ : Od m → H) Q = chi (t a j • vecMulVec q q) Q • Ψ Q :=
        ae_all_iff.2 fun j => coeFn_mulLp _ _ _ Ψ
      have hall2 : ∀ᵐ Q ∂haarO m, ∀ j : ℤ,
          ((c a j • mulLp (chi (t a j • vecMulVec q q)) (chi_continuous _).measurable
            (fun Q => (norm_chi _ Q).le) Ψ : Lp H 2 (haarO m)) : Od m → H) Q =
          c a j • (mulLp (chi (t a j • vecMulVec q q)) (chi_continuous _).measurable
            (fun Q => (norm_chi _ Q).le) Ψ : Od m → H) Q :=
        ae_all_iff.2 fun j => Lp.coeFn_smul _ _
      filter_upwards [coeFn_mulLp (p a) (hpm a) (hpb a) Ψ, Lp_coeFn_sum (Finset.Icc (-(a : ℤ)) a)
        (fun j => c a j • mulLp (chi (t a j • vecMulVec q q)) (chi_continuous _).measurable
          (fun Q => (norm_chi _ Q).le) Ψ), hall, hall2] with Q h1 h2 h3 h4
      rw [h1, h2, Finset.sum_apply, hp2 a Q, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h4 j, h3 j, smul_smul]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (VH_mulChi _ (rank_smul_vecMulVec_le q (t a j)) Ψ hΨ)
  have ht := tendsto_mulLp p hpm hpb (phase q τ) (phase_measurable q τ) (norm_phase_le q τ) hpl Ψ
  have hcl : IsClosed (VH m (r + 1) H : Set (Lp H 2 (haarO m))) := by
    unfold VH; exact Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto ht (Eventually.of_forall hmem)

end General

section Body

lemma dn_le (n : ℕ) : dn n ≤ n := by unfold dn; omega

lemma sum_fin_dite {n d : ℕ} (hdn : d ≤ n) (F : Fin d → ℝ) :
    ∑ i : Fin n, (if h : i.1 < d then F ⟨i.1, h⟩ else 0) = ∑ i : Fin d, F i := by
  let f : ℕ → ℝ := fun k => if h : k < d then F ⟨k, h⟩ else 0
  have h1 : ∑ i : Fin n, (if h : i.1 < d then F ⟨i.1, h⟩ else 0) = ∑ k ∈ Finset.range n, f k :=
    Fin.sum_univ_eq_sum_range f n
  have h2 : ∑ i : Fin d, F i = ∑ k ∈ Finset.range d, f k := by
    rw [← Fin.sum_univ_eq_sum_range f d]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, i.2]
  rw [h1, h2]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hdn)
  intro k _ hk'
  simp only [Finset.mem_range] at hk'
  simp [f, hk']

noncomputable def A1 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if i.1 < dn n ∧ j.1 < dn n then (1 / 2 + 2 * gd (dn n)) * (if i = j then 1 else 0)
  else if i = j then 1 else 0

noncomputable def BM {n : ℕ} (M : Matrix (Fin (dn n)) (Fin (dn n)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if h : i.1 < dn n ∧ j.1 < dn n then
    (1 / 4) * (M ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ + M ⟨j.1, h.2⟩ ⟨i.1, h.1⟩)
  else 0

lemma Abar_eq {n : ℕ} (Q : Od (dn n)) :
    Abar Q = A1 n + BM (Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ) := by
  ext i j
  by_cases h : i.1 < dn n ∧ j.1 < dn n
  · simp only [Abar, A1, BM, AQ, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, dif_pos h, if_pos h]
    have : ((⟨i.1, h.1⟩ : Fin (dn n)) = ⟨j.1, h.2⟩) ↔ i = j := by
      rw [Fin.mk.injEq, Fin.val_inj]
    by_cases hij : i = j
    · rw [if_pos (this.2 hij), if_pos hij]; try ring
    · rw [if_neg (fun h' => hij (this.1 h')), if_neg hij]; try ring
  · simp only [Abar, A1, BM, Matrix.of_apply, Matrix.add_apply, dif_neg h, if_neg h, add_zero]

/-- the first `dn n` coordinates -/
def vd {n : ℕ} (v : Fin n → ℝ) : Fin (dn n) → ℝ := fun i => v (Fin.castLE (dn_le n) i)

noncomputable def Gq {n : ℕ} (M : Matrix (Fin (dn n)) (Fin (dn n)) ℝ) (v : Fin n → ℝ)
    (a : Fin (dn n)) : ℝ :=
  ∑ b : Fin (dn n), vd v a * ((1 / 4) * (M a b + M b a)) * vd v b

lemma quad_BM {n : ℕ} (M : Matrix (Fin (dn n)) (Fin (dn n)) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (BM M *ᵥ v) = (1 / 2) * (vd v ⬝ᵥ (M *ᵥ vd v)) := by
  have step1 : ∀ i : Fin n, v i * ∑ j, BM M i j * v j =
      if hi : i.1 < dn n then Gq M v ⟨i.1, hi⟩ else 0 := by
    intro i
    by_cases hi : i.1 < dn n
    · rw [dif_pos hi, Finset.mul_sum, Gq, ← sum_fin_dite (dn_le n)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < dn n
      · rw [dif_pos hj]
        simp only [BM, Matrix.of_apply, dif_pos (And.intro hi hj), vd]
        have e1 : Fin.castLE (dn_le n) ⟨i.1, hi⟩ = i := Fin.ext rfl
        have e2 : Fin.castLE (dn_le n) ⟨j.1, hj⟩ = j := Fin.ext rfl
        rw [e1, e2]; ring
      · rw [dif_neg hj]
        simp only [BM, Matrix.of_apply,
          dif_neg (fun h : i.1 < dn n ∧ j.1 < dn n => hj h.2)]
        ring
    · rw [dif_neg hi]
      have : ∀ j, BM M i j = 0 := fun j => by
        simp only [BM, Matrix.of_apply, dif_neg (fun h : i.1 < dn n ∧ j.1 < dn n => hi h.1)]
      simp [this]
  have h1 : v ⬝ᵥ (BM M *ᵥ v) = ∑ i : Fin n, v i * ∑ j, BM M i j * v j := by
    simp only [dotProduct, mulVec]
  rw [h1, Finset.sum_congr rfl fun i _ => step1 i, sum_fin_dite (dn_le n) (Gq M v)]
  simp only [Gq, dotProduct, mulVec, Finset.mul_sum]
  have e1 : ∀ a b : Fin (dn n), vd v a * ((1 / 4) * (M a b + M b a)) * vd v b =
      (1 / 4) * (vd v a * (M a b * vd v b)) + (1 / 4) * (vd v b * (M b a * vd v a)) := by
    intros; ring
  simp only [e1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => (1 / 4 : ℝ) * (vd v b * (M b a * vd v a)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma mem_hardBody_iff {n : ℕ} (s : ℝ) (Q : Od (dn n)) (y : Ambient n) :
    y ∈ hardBody s Q ↔ vd y.ofLp ⬝ᵥ ((Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ) *ᵥ vd y.ofLp) ≤
      2 * (s ^ 2 - y.ofLp ⬝ᵥ (A1 n *ᵥ y.ofLp)) := by
  unfold hardBody
  simp only [Set.mem_ofPred_eq]
  rw [Abar_eq, Matrix.add_mulVec, dotProduct_add, quad_BM]
  constructor <;> intro h <;> linarith

end Body

section Oracle

variable {n : ℕ} (G : Finset (Ambient n)) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]

lemma coeFn_flipOn (S : Set G) (hS : MeasurableSet S) (h : QReg (Measure.count : Measure G) W) :
    (flipOn (Measure.count : Measure G) W S hS h : G → PiLp 2 fun _ : Bool => W)
      =ᵐ[Measure.count] flipFun W S h :=
  MemLp.coeFn_toLp (memLp_flipFun _ W hS (Lp.memLp h))

open scoped Classical in
lemma flipOn_decomp (S : Set G) (hS : MeasurableSet S) (h : QReg (Measure.count : Measure G) W) :
    flipOn (Measure.count : Measure G) W S hS h = h + ∑ y : G, (if y ∈ S then (1 : ℂ) else 0) •
      (flipOn (Measure.count : Measure G) W {y} (measurableSet_singleton y) h - h) := by
  refine Lp.ext ?_
  have hall : ∀ᵐ z ∂(Measure.count : Measure G), ∀ y : G,
      (flipOn Measure.count W {y} (measurableSet_singleton y) h : G → _) z = flipFun W {y} h z :=
    ae_all_iff.2 fun y => coeFn_flipOn G W {y} _ h
  have hall2 : ∀ᵐ z ∂(Measure.count : Measure G), ∀ y : G,
      (((if y ∈ S then (1 : ℂ) else 0) •
        (flipOn Measure.count W {y} (measurableSet_singleton y) h - h) :
          QReg (Measure.count : Measure G) W) : G → _) z
        = (if y ∈ S then (1 : ℂ) else 0) •
          ((flipOn Measure.count W {y} (measurableSet_singleton y) h : G → _) z - h z) := by
    refine ae_all_iff.2 fun y => ?_
    filter_upwards [Lp.coeFn_smul (if y ∈ S then (1 : ℂ) else 0)
        (flipOn Measure.count W {y} (measurableSet_singleton y) h - h),
      Lp.coeFn_sub (flipOn Measure.count W {y} (measurableSet_singleton y) h) h] with z h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply]
  filter_upwards [coeFn_flipOn G W S hS h, Lp.coeFn_add h (∑ y : G, (if y ∈ S then (1 : ℂ) else 0) •
      (flipOn (Measure.count : Measure G) W {y} (measurableSet_singleton y) h - h)),
    Lp_coeFn_sum Finset.univ (fun y : G => (if y ∈ S then (1 : ℂ) else 0) •
      (flipOn (Measure.count : Measure G) W {y} (measurableSet_singleton y) h - h)),
    hall, hall2] with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Finset.sum_apply]
  simp only [h5, h4]
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z) ?_]
  · have hz1 : flipFun W {z} h z = swapBit W (h z) := by
      unfold flipFun; rw [if_pos (Set.mem_singleton z)]
    rw [hz1]
    by_cases hz : z ∈ S
    · unfold flipFun; rw [if_pos hz, if_pos hz, one_smul]; abel
    · unfold flipFun; rw [if_neg hz, if_neg hz, zero_smul, add_zero]
  · intro y _ hyz
    have : flipFun W {y} h z = h z := by
      unfold flipFun; rw [if_neg]; exact fun hm => hyz (Set.mem_singleton_iff.1 hm).symm
    rw [this, sub_self, smul_zero]

end Oracle

theorem hasCost {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (G : Finset (Ambient n)) (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] :
    HasFourierRankCost (fun Q : Od (dn n) =>
      hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q) 1 := by
  classical
  have hd : 2 ≤ dn n := by unfold dn; omega
  have hev : Even (dn n) := ⟨n / 2, by unfold dn; ring⟩
  let q : G → Fin (dn n) → ℝ := fun y => vd (y : Ambient n).ofLp
  let τ : G → ℝ := fun y =>
    2 * (s ^ 2 - (y : Ambient n).ofLp ⬝ᵥ (A1 n *ᵥ (y : Ambient n).ofLp))
  let D : G → QReg (Measure.count : Measure G) W →L[ℂ] QReg (Measure.count : Measure G) W :=
    fun y => ((flipOn (Measure.count : Measure G) W {y}
      (measurableSet_singleton y)).toContinuousLinearEquiv :
        QReg (Measure.count : Measure G) W →L[ℂ] QReg (Measure.count : Measure G) W) -
      ContinuousLinearMap.id ℂ _
  have hdec : ∀ (Q : Od (dn n)) (h : QReg (Measure.count : Measure G) W),
      hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q h
        = h + ∑ y : G, ((1 / 2 : ℂ) • D y h - (1 / 2 : ℂ) • (phase (q y) (τ y) Q • D y h)) := by
    intro Q h
    unfold hardOracle
    rw [flipOn_decomp]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have hD : D y h = flipOn (Measure.count : Measure G) W {y} (measurableSet_singleton y) h - h :=
      rfl
    rw [hD]
    by_cases hy : (y : Ambient n) ∈ hardBody s Q
    · have hph : phase (q y) (τ y) Q = -1 := by
        unfold phase; rw [if_pos ((mem_hardBody_iff s Q y).1 hy)]
      rw [if_pos (show y ∈ Subtype.val ⁻¹' hardBody s Q from hy), hph, neg_one_smul, smul_neg,
        sub_neg_eq_add, ← add_smul]
      norm_num
    · have hph : phase (q y) (τ y) Q = 1 := by
        unfold phase; rw [if_neg (fun h' => hy ((mem_hardBody_iff s Q y).2 h'))]
      rw [if_neg (show y ∉ Subtype.val ⁻¹' hardBody s Q from hy), hph, one_smul, sub_self,
        zero_smul]
  have hsymm : ∀ (Q : Od (dn n)) (h : QReg (Measure.count : Measure G) W),
      (hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q).symm h =
        hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q h :=
    fun Q h => rfl
  intro r Ψ hΨ
  let A : G → Lp (QReg (Measure.count : Measure G) W) 2 (haarO (dn n)) := fun y =>
    (D y).compLpL 2 (haarO (dn n)) Ψ
  let T : G → Lp (QReg (Measure.count : Measure G) W) 2 (haarO (dn n)) := fun y =>
    (1 / 2 : ℂ) • A y - (1 / 2 : ℂ) • mulLp (phase (q y) (τ y)) (phase_measurable _ _)
      (norm_phase_le _ _) (A y)
  have hT : ∀ y, (T y : Od (dn n) → QReg (Measure.count : Measure G) W) =ᵐ[haarO (dn n)]
      fun Q => (1 / 2 : ℂ) • D y (Ψ Q) - (1 / 2 : ℂ) • (phase (q y) (τ y) Q • D y (Ψ Q)) := by
    intro y
    filter_upwards [Lp.coeFn_sub ((1 / 2 : ℂ) • A y) ((1 / 2 : ℂ) • mulLp (phase (q y) (τ y))
        (phase_measurable _ _) (norm_phase_le _ _) (A y)),
      Lp.coeFn_smul (1 / 2 : ℂ) (A y),
      Lp.coeFn_smul (1 / 2 : ℂ) (mulLp (phase (q y) (τ y)) (phase_measurable _ _)
        (norm_phase_le _ _) (A y)),
      (D y).coeFn_compLpL (p := 2) (μ := haarO (dn n)) Ψ,
      coeFn_mulLp (phase (q y) (τ y)) (phase_measurable _ _) (norm_phase_le _ _) (A y)]
      with Q h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h5, h4]
  have hmem : Ψ + ∑ y : G, T y ∈ VH (dn n) (r + 1) (QReg (Measure.count : Measure G) W) := by
    refine Submodule.add_mem _ (VH_mono (Nat.le_succ r) hΨ) (Submodule.sum_mem _ fun y _ => ?_)
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (VH_mono (Nat.le_succ r)
      (VH_compLp (D y) Ψ hΨ))) (Submodule.smul_mem _ _ ?_)
    exact VH_mul_phase hd hev (q y) (τ y) (A y) (VH_compLp (D y) Ψ hΨ)
  have hae : (⇑(Ψ + ∑ y : G, T y) : Od (dn n) → QReg (Measure.count : Measure G) W)
      =ᵐ[haarO (dn n)] fun Q =>
        hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q (Ψ Q) := by
    filter_upwards [Lp.coeFn_add Ψ (∑ y : G, T y), Lp_coeFn_sum Finset.univ T,
      ae_all_iff.2 hT] with Q h1 h2 h3
    rw [h1, Pi.add_apply, h2, Finset.sum_apply, hdec]
    congr 1
    exact Finset.sum_congr rfl fun y _ => h3 y
  refine ⟨⟨_, hmem, hae⟩, ⟨_, hmem, ?_⟩⟩
  filter_upwards [hae] with Q hQ
  rw [hQ, hsymm]

end L43Aux

/-- Lemma 4.3 (Fourier-rank growth for exact membership). After `M` calls to exact membership for
`K_{s,Q}` on a finite grid, every purified algorithmic state lies in `V_M^{(d)} ⊗̂ H_alg`, and every
final outcome probability belongs to `A_{2M}^{(d)}`.

Augustino et al., *Near-Optimal Quantum Lower Bounds for Convex Optimization via Fourier Rank*, arXiv:2609.09035, Lemma 4.3, p. 26.

**Formalization Note.** The first conjunct is the cost-one fact the paper's proof establishes: the
oracle family has Fourier-rank cost at most one. A state after `M` calls is the final state of a
circuit with `C.T = M`. The grid is `Y = G` with counting measure, and `W` is any workspace. -/
theorem solution {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (G : Finset (Ambient n)) (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] :
    HasFourierRankCost (fun Q : Od (dn n) =>
      hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q) 1 ∧
    ∀ C : QueryCircuit (QReg (Measure.count : Measure G) W),
      (∃ Φ ∈ VH (dn n) C.T (QReg (Measure.count : Measure G) W),
        Φ =ᵐ[haarO (dn n)] fun Q => C.finalState fun _ =>
          hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q) ∧
      ∀ E : QReg (Measure.count : Measure G) W →L[ℂ] QReg (Measure.count : Measure G) W,
        E.IsPositive → (1 - E).IsPositive →
        ∃ f ∈ Ar (dn n) (2 * C.T), f =ᵐ[haarO (dn n)] fun Q =>
          inner ℂ (C.finalState fun _ =>
              hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q)
            (E (C.finalState fun _ =>
              hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q)) := by
  have hcost := L43Aux.hasCost hn s G W
  refine ⟨hcost, fun C => ?_⟩
  have h33 := theorem_3_3 C (fun Q _ =>
    hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q)
    (fun _ => 1) (fun _ => hcost)
  have hsum : (∑ _j : Fin C.T, (1 : ℕ)) = C.T := by simp
  rw [hsum] at h33
  exact ⟨h33.1, h33.2.1⟩

