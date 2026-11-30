-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.optional_sampling_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:26:43.316881+00:00
-- url     : https://prove2.me/submissions/75c1478d-0f86-49fb-b4e6-834b64c721f8

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology
open scoped NNReal ENNReal

namespace OSBc

noncomputable def gp (n : ℕ) (T0 : ℝ≥0) (k : ℕ) : ℝ≥0 := min ((k : ℝ≥0) / 2 ^ n) T0

noncomputable def idx (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(2 : ℝ≥0) ^ n * t⌋₊ + 1

lemma gp_mono (n : ℕ) (T0 : ℝ≥0) : Monotone (gp n T0) := by
  intro a b h
  unfold gp
  gcongr

lemma gp_le (n : ℕ) (T0 : ℝ≥0) (k : ℕ) : gp n T0 k ≤ T0 := min_le_right _ _

lemma idx_le_iff (n : ℕ) (t : ℝ≥0) (k : ℕ) : idx n t ≤ k ↔ t < (k : ℝ≥0) / 2 ^ n := by
  unfold idx
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), lt_div_iff₀ (by positivity), mul_comm]

lemma idx_mono (n : ℕ) {s t : ℝ≥0} (h : s ≤ t) : idx n s ≤ idx n t := by
  unfold idx
  gcongr

lemma le_gp_idx (n : ℕ) (T0 t : ℝ≥0) (ht : t ≤ T0) : t ≤ gp n T0 (idx n t) := by
  unfold gp
  refine le_min ?_ ht
  exact ((idx_le_iff n t (idx n t)).1 le_rfl).le

lemma gp_idx_le (n : ℕ) (T0 t : ℝ≥0) : gp n T0 (idx n t) ≤ t + (1 / 2) ^ n := by
  unfold gp
  refine (min_le_left _ _).trans ?_
  rw [← NNReal.coe_le_coe]
  unfold idx
  push_cast
  have h1 : ((⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) : ℝ) ≤ (2 : ℝ) ^ n * t := by
    have := Nat.floor_le (a := (2 : ℝ≥0) ^ n * t) (by positivity)
    exact_mod_cast this
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2]
  have : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have h3 : ((⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) : ℝ) = ((⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℕ) : ℝ) := by simp
  rw [h3] at h1
  nlinarith

lemma tendsto_gp_idx (T0 t : ℝ≥0) (ht : t ≤ T0) :
    Tendsto (fun n => gp n T0 (idx n t)) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => le_gp_idx n T0 t ht) (fun n => gp_idx_le n T0 t)

section
variable {Ω : Type*} [MeasurableSpace Ω]

lemma meas_idx_le (M : Model Ω) (T0 : ℝ≥0) (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) (n k : ℕ) :
    MeasurableSet[M.filtration (gp n T0 k)] {ω | idx n (τ ω) ≤ k} := by
  simp_rw [idx_le_iff]
  by_cases h : (k : ℝ≥0) / 2 ^ n ≤ T0
  · have : gp n T0 k = (k : ℝ≥0) / 2 ^ n := min_eq_left h
    rw [this]; exact hopt _
  · push Not at h
    have : {ω | τ ω < (k : ℝ≥0) / 2 ^ n} = Set.univ :=
      Set.eq_univ_of_forall fun ω => (hτ ω).trans_lt h
    rw [this]; exact @MeasurableSet.univ _ (M.filtration _)

lemma meas_idx_eq (M : Model Ω) (T0 : ℝ≥0) (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) (n k : ℕ) :
    MeasurableSet[M.filtration (gp n T0 k)] {ω | idx n (τ ω) = k} := by
  cases k with
  | zero =>
    have : {ω | idx n (τ ω) = 0} = {ω | idx n (τ ω) ≤ 0} := by ext; simp
    rw [this]; exact meas_idx_le M T0 τ hτ hopt n 0
  | succ j =>
    have : {ω | idx n (τ ω) = j + 1} =
        {ω | idx n (τ ω) ≤ j + 1} \ {ω | idx n (τ ω) ≤ j} := by ext; simp; omega
    rw [this]
    exact (meas_idx_le M T0 τ hτ hopt n (j + 1)).diff
      (M.filtration.mono (gp_mono n T0 (Nat.le_succ j)) _ (meas_idx_le M T0 τ hτ hopt n j))


lemma meas_comp (M : Model Ω) (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0)
    (hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s)) (n : ℕ) (i : Ω → ℕ)
    (hi : ∀ k, MeasurableSet {ω | i ω = k}) :
    Measurable (fun ω => Y (gp n T0 (i ω)) ω) := by
  have h1 : Measurable (fun p : Ω × ℕ => Y (gp n T0 p.2) p.1) :=
    measurable_from_prod_countable_left fun k => by
      have hk : Measurable (Y (gp n T0 k)) :=
        (hadapt (gp n T0 k) (gp_le n T0 k)).mono (M.filtration.le (gp n T0 k)) le_rfl
      exact hk
  have h2 : Measurable i := measurable_to_countable' fun k => by
    have : i ⁻¹' {k} = {ω | i ω = k} := rfl
    rw [this]; exact hi k
  have h2' : Measurable (fun ω => (ω, i ω)) := measurable_id.prodMk h2
  have h3 := h1.comp h2'
  have e : ((fun p : Ω × ℕ => Y (gp n T0 p.2) p.1) ∘ (fun ω => (ω, i ω))) =
      (fun ω => Y (gp n T0 (i ω)) ω) := by
    funext ω; simp only [Function.comp_apply]
  rw [e] at h3
  exact h3

lemma path_tendsto (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic T0)) (t : ℝ≥0) (ht : t ≤ T0) (ω : Ω) :
    Tendsto (fun n => Y (gp n T0 (idx n t)) ω) atTop (𝓝 (Y t ω)) := by
  have h := (hcont ω t ht).tendsto
  refine h.comp ?_
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_gp_idx T0 t ht, Eventually.of_forall fun n => gp_le n T0 _⟩

def msp (M : Model Ω) (T0 : ℝ≥0) (n : ℕ) (i : Ω → ℕ)
    (hE : ∀ k, MeasurableSet[M.filtration (gp n T0 k)] {ω | i ω = k}) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ k, MeasurableSet[M.filtration (gp n T0 k)] (A ∩ {ω | i ω = k})
  measurableSet_empty k := by
    rw [Set.empty_inter]; exact @MeasurableSet.empty _ (M.filtration _)
  measurableSet_compl A hA k := by
    have : Aᶜ ∩ {ω | i ω = k} = {ω | i ω = k} \ (A ∩ {ω | i ω = k}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]; exact (hE k).diff (hA k)
  measurableSet_iUnion f hf k := by
    rw [Set.iUnion_inter]; exact MeasurableSet.iUnion fun j => hf j k

lemma msp_iff (M : Model Ω) (T0 : ℝ≥0) (n : ℕ) (i : Ω → ℕ)
    (hE : ∀ k, MeasurableSet[M.filtration (gp n T0 k)] {ω | i ω = k}) (A : Set Ω) :
    MeasurableSet[msp M T0 n i hE] A ↔
      ∀ k, MeasurableSet[M.filtration (gp n T0 k)] (A ∩ {ω | i ω = k}) := Iff.rfl

noncomputable def stv (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0) (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  Y (gp n T0 (idx n (τ ω))) ω

lemma cover (T0 : ℝ≥0) (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0) (n : ℕ) (A : Set Ω) :
    A = ⋃ k ∈ Finset.range (idx n T0 + 1), A ∩ {ω | idx n (τ ω) = k} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_range, exists_prop]
  constructor
  · intro h; exact ⟨idx n (τ ω), Nat.lt_succ_of_le (idx_mono n (hτ ω)), h, rfl⟩
  · rintro ⟨k, _, h, _⟩; exact h

end
end OSBc

open OSBc in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic T0))
    (hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s))
    (hint : ∀ s, s ≤ T0 → Integrable (Y s) M.P)
    (hmart : ∀ s, s ≤ T0 → ∀ A, MeasurableSet[M.filtration s] A →
      ∫ ω in A, Y s ω ∂M.P = ∫ ω in A, Y T0 ω ∂M.P)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    ∫ ω, Y (τ ω) ω ∂M.P = ∫ ω, Y T0 ω ∂M.P := by
  haveI := M.probability
  have hE : ∀ n k, MeasurableSet[M.filtration (gp n T0 k)] {ω | idx n (τ ω) = k} :=
    fun n k => meas_idx_eq M T0 τ hτ hopt n k
  have hEa : ∀ n k, MeasurableSet {ω | idx n (τ ω) = k} := fun n k => M.filtration.le _ _ (hE n k)
  have hFm : ∀ n, Measurable (stv Y T0 τ n) := fun n =>
    meas_comp M Y T0 hadapt n (fun ω => idx n (τ ω)) (hEa n)
  have hYi : ∀ n k, Integrable (Y (gp n T0 k)) M.P := fun n k => hint _ (gp_le n T0 k)
  have hrep : ∀ n, stv Y T0 τ n = fun ω => ∑ k ∈ Finset.range (idx n T0 + 1),
      {ω | idx n (τ ω) = k}.indicator (Y (gp n T0 k)) ω := by
    intro n; funext ω
    rw [Finset.sum_eq_single (idx n (τ ω))]
    · simp [Set.indicator_apply, stv]
    · intro b _ hb; simp [Set.indicator_apply, Ne.symm hb]
    · intro h; exfalso; exact h (Finset.mem_range.2 (Nat.lt_succ_of_le (idx_mono n (hτ ω))))
  have hFi : ∀ n, Integrable (stv Y T0 τ n) M.P := by
    intro n
    rw [hrep n]
    exact integrable_finsetSum _ fun k _ => (hYi n k).indicator (hEa n k)
  have hset : ∀ n A, (∀ k, MeasurableSet[M.filtration (gp n T0 k)] (A ∩ {ω | idx n (τ ω) = k})) →
      ∫ ω in A, stv Y T0 τ n ω ∂M.P = ∫ ω in A, Y T0 ω ∂M.P := by
    intro n A hA
    have hAk : ∀ k, MeasurableSet (A ∩ {ω | idx n (τ ω) = k}) := fun k => M.filtration.le _ _ (hA k)
    have hdisj : Set.PairwiseDisjoint ((Finset.range (idx n T0 + 1) : Finset ℕ) : Set ℕ)
        (fun k => A ∩ {ω | idx n (τ ω) = k}) := by
      intro a _ b _ hab
      exact Set.disjoint_left.2 fun ω h1 h2 => hab (h1.2.symm.trans h2.2)
    rw [cover T0 τ hτ n A,
      integral_biUnion_finset _ (fun k _ => hAk k) hdisj (fun k _ => (hFi n).integrableOn),
      integral_biUnion_finset _ (fun k _ => hAk k) hdisj (fun k _ => (hint T0 le_rfl).integrableOn)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_congr_fun (hAk k) (g := Y (gp n T0 k)) (fun ω hω => by
      show Y (gp n T0 (idx n (τ ω))) ω = Y (gp n T0 k) ω
      rw [show idx n (τ ω) = k from hω.2])]
    exact hmart _ (gp_le n T0 k) _ (hA k)
  have hm : ∀ n, msp M T0 n (fun ω => idx n (τ ω)) (hE n) ≤ (inferInstance : MeasurableSpace Ω) := by
    intro n A hA
    rw [msp_iff] at hA
    rw [cover T0 τ hτ n A]
    exact Finset.measurableSet_biUnion _ fun k _ => M.filtration.le _ _ (hA k)
  have hFmeas : ∀ n, Measurable[msp M T0 n (fun ω => idx n (τ ω)) (hE n)] (stv Y T0 τ n) := by
    intro n B hB
    rw [msp_iff]
    intro k
    have : stv Y T0 τ n ⁻¹' B ∩ {ω | idx n (τ ω) = k} =
        Y (gp n T0 k) ⁻¹' B ∩ {ω | idx n (τ ω) = k} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, stv]
      constructor
      · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; rw [← h2] at h1; exact ⟨h1, h2⟩
    rw [this]
    exact (hadapt _ (gp_le n T0 k) hB).inter (hE n k)
  have hce : ∀ n, stv Y T0 τ n =ᵐ[M.P] M.P[Y T0 | msp M T0 n (fun ω => idx n (τ ω)) (hE n)] :=
    fun n => ae_eq_condExp_of_forall_setIntegral_eq (hm n) (hint T0 le_rfl)
      (fun A _ _ => (hFi n).integrableOn) (fun A hA _ => hset n A ((msp_iff _ _ _ _ _ A).1 hA))
      (hFmeas n).aestronglyMeasurable
  have hUI0 := (hint T0 le_rfl).uniformIntegrable_condExp hm
  have hUI : UniformIntegrable (fun n => stv Y T0 τ n) 1 M.P :=
    (uniformIntegrable_congr_ae hce).2 hUI0
  have hlim : ∀ ω, Tendsto (fun n => stv Y T0 τ n ω) atTop (𝓝 (Y (τ ω) ω)) :=
    fun ω => path_tendsto Y T0 hcont (τ ω) (hτ ω) ω
  have hgi : Integrable (fun ω => Y (τ ω) ω) M.P :=
    hUI.integrable_of_ae_tendsto (ae_of_all _ hlim)
  have hL1 := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun n => (hFm n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hgi) hUI.unifIntegrable
    (ae_of_all _ hlim)
  have hT := tendsto_integral_of_L1' (fun ω => Y (τ ω) ω) hgi.aestronglyMeasurable
    (Eventually.of_forall hFi) hL1
  have hconst : ∀ n, ∫ ω, stv Y T0 τ n ω ∂M.P = ∫ ω, Y T0 ω ∂M.P := by
    intro n
    have := hset n Set.univ (fun k => by rw [Set.univ_inter]; exact hE n k)
    simpa using this
  simp_rw [hconst] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds
