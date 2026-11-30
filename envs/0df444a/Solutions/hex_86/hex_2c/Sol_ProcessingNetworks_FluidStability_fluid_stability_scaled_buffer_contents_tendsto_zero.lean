-- Prove2me | solution 1 for ProcessingNetworks.FluidStability.fluid_stability_scaled_buffer_contents_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T12:31:12.007102+00:00
-- url     : https://prove2.me/submissions/5edb763b-0e31-4852-abf8-9b3981b6c678

import Definitions.hex_02.hex_79.Def_ProcessingNetworks_FluidStability_FluidLimitStable
import Definitions.hex_85.hex_0e.Def_ProcessingNetworks_FluidStability_SPNProcessFamily
import Mathlib
import Theorems.hex_b1.hex_23.Thm_ProcessingNetworks_FluidStability_fluid_limit_compactness

set_option autoImplicit false

open Filter Topology

namespace ChenWhitt93.JumpDiffusion

theorem monotone_uoc_of_pointwise (yn : ℕ → ℝ → ℝ) (y : ℝ → ℝ)
    (hm : ∀ n, MonotoneOn (yn n) (Set.Ici 0)) (hc : ContinuousOn y (Set.Ici 0))
    (hpt : ∀ s, 0 ≤ s → Tendsto (fun n => yn n s) atTop (𝓝 (y s))) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc (0:ℝ) T, ‖yn n t-y t‖ < ε := by
  intro T ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hc.mono Set.Icc_subset_Ici_self : ContinuousOn y (Set.Icc 0 T))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ,hδ,huc⟩ := huc (ε/2) (by positivity)
  have hloc : ∀ s ∈ Set.Icc (0:ℝ) T,
      ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 s,
        p.2 ∈ Set.Icc (0:ℝ) T → |yn p.1 p.2-y p.2| < ε := by
    intro s hs
    let a := max 0 (s-δ/2)
    let b := min T (s+δ/2)
    have has : a ≤ s := max_le hs.1 (by linarith)
    have hsb : s ≤ b := le_min hs.2 (by linarith)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb0 : 0 ≤ b := hs.1.trans hsb
    have haT : a ≤ T := has.trans hs.2
    have hbT : b ≤ T := min_le_left _ _
    have hae := (Metric.tendsto_nhds.1 (hpt a ha0)) (ε/2) (by positivity)
    have hbe := (Metric.tendsto_nhds.1 (hpt b hb0)) (ε/2) (by positivity)
    refine eventually_prod_iff.2 ⟨_,hae.and hbe,Metric.ball s (δ/2),
      Metric.ball_mem_nhds _ (by positivity),?_⟩
    intro n hn v hv hvT
    have hv' : dist v s < δ/2 := hv
    rw [Real.dist_eq,abs_lt] at hv'
    have hav : a ≤ v := max_le hvT.1 (by linarith [hv'.1])
    have hvb : v ≤ b := le_min hvT.2 (by linarith [hv'.2])
    have hda : dist a v < δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hav)]
      linarith [le_max_right (0:ℝ) (s-δ/2),hv'.2]
    have hdb : dist b v < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hvb)]
      linarith [min_le_right T (s+δ/2),hv'.1]
    have hya := huc a ⟨ha0,haT⟩ v hvT hda
    have hyb := huc b ⟨hb0,hbT⟩ v hvT hdb
    rw [Real.dist_eq,abs_lt] at hya hyb
    obtain ⟨hna,hnb⟩ := hn
    rw [Real.dist_eq,abs_lt] at hna hnb
    have hnlo := hm n (Set.mem_Ici.2 ha0) (Set.mem_Ici.2 hvT.1) hav
    have hnhi := hm n (Set.mem_Ici.2 hvT.1) (Set.mem_Ici.2 hb0) hvb
    rw [abs_lt]
    constructor <;> linarith
  have hbox := isCompact_Icc.mem_prod_nhdsSet_of_forall hloc
  obtain ⟨A,hA,U,hU,hsub⟩ := eventually_prod_iff.1 hbox
  filter_upwards [hA] with n hn
  intro s hs
  rw [Real.norm_eq_abs]
  exact hsub hn (hU.self_of_nhdsSet s hs) hs

end ChenWhitt93.JumpDiffusion


namespace ProcessingNetworks.FluidStability

open MeasureTheory ProbabilityTheory Filter Topology ProcessingNetworks.Stability

-- The elementary finite-sum and finite-pool estimates are adapted from Shuze Chen's
-- accepted corrected FCFS proof (Prove2Me e57b19c7-3564-42e3-9663-fed6ff5318e8).
private lemma fcfs_lin_bound {e : ℕ → ℝ} (he : Tendsto (fun k : ℕ => e k / k) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ k : ℕ, |e k| ≤ ε * k + C := by
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp he) ε hε
  refine ⟨∑ k ∈ Finset.range (K+1), |e k|, fun k => ?_⟩
  have hC : 0 ≤ ∑ k ∈ Finset.range (K+1), |e k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hk : k ≤ K
  · have : |e k| ≤ ∑ k ∈ Finset.range (K+1), |e k| :=
      Finset.single_le_sum (f := fun k => |e k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have : 0 ≤ ε * k := by positivity
    linarith
  · push Not at hk
    have h1 := hK k hk.le
    rw [Real.dist_eq, sub_zero] at h1
    have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos] at h1
    linarith


/-- finite-index supremum in `ℝ` written as an `iSup` over `ℕ`. -/
private lemma fcfs_biSup_eq (f : ℕ → ℝ) (n : ℕ) :
    (⨆ k ∈ Finset.range n, f k) = ⨆ k : ℕ, (if k < n then f k else 0) := by
  congr 1; ext k
  by_cases hk : k < n
  · rw [if_pos hk, ciSup_pos (Finset.mem_range.mpr hk)]
  · rw [if_neg hk, ciSup_neg (by simpa using hk), Real.sSup_empty]

private lemma fcfs_biSup_bdd (f : ℕ → ℝ) (n : ℕ) :
    BddAbove (Set.range fun k : ℕ => (if k < n then f k else 0)) := by
  refine ⟨∑ j ∈ Finset.range n, |f j|, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h0 : 0 ≤ ∑ j ∈ Finset.range n, |f j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hk : k < n
  · simp only [if_pos hk]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk))
  · simp only [if_neg hk]; exact h0

private lemma fcfs_biSup_nonneg (f : ℕ → ℝ) (n : ℕ) : 0 ≤ ⨆ k ∈ Finset.range n, f k := by
  rw [fcfs_biSup_eq]
  exact le_ciSup_of_le (fcfs_biSup_bdd f n) n (by simp)

private lemma fcfs_le_biSup (f : ℕ → ℝ) {n k : ℕ} (hk : k < n) : f k ≤ ⨆ k ∈ Finset.range n, f k := by
  rw [fcfs_biSup_eq]
  exact le_ciSup_of_le (fcfs_biSup_bdd f n) k (by simp [hk])

private lemma fcfs_biSup_le (f : ℕ → ℝ) (n : ℕ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k < n, f k ≤ M) :
    (⨆ k ∈ Finset.range n, f k) ≤ M := by
  rw [fcfs_biSup_eq]
  apply ciSup_le
  intro k
  by_cases hk : k < n
  · simp only [if_pos hk]; exact hM k hk
  · simp only [if_neg hk]; exact hM0

lemma fcfs_sum_delayedTerm_split {Ω : Type*} {I J : ℕ} {β : Type*} [AddCommMonoid β]
    (N0 : Fin J → ℕ) (Psi : Fin J → ℕ → Ω → ℝ × (Fin I → ℕ)) (v : Fin J → ℕ → Ω → ℝ)
    (φ : Fin J → ℕ → Ω → Fin I → ℕ) (j : Fin J) (ω : Ω) (g : ℝ × (Fin I → ℕ) → β) (n : ℕ) :
    ∑ k ∈ Finset.range n, g (delayedTerm N0 Psi v φ j k ω) =
      ∑ k ∈ Finset.range (min n (N0 j)), g (Psi j k ω) +
      ∑ ℓ ∈ Finset.range (n - N0 j), g (v j ℓ ω, φ j ℓ ω) := by
  have hn : n = min n (N0 j) + (n - N0 j) := by omega
  conv_lhs => rw [hn]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_range] at hk
    simp [delayedTerm, show k < N0 j by omega]
  · apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_range] at hk
    have h1 : ¬ (min n (N0 j) + k < N0 j) := by omega
    have h2 : min n (N0 j) + k - N0 j = k := by omega
    simp only [delayedTerm, h1, if_false, h2]


section
variable {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K} {dat : FluidEquationData I J K}
    {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ} {φ : Fin J → ℕ → Ω → Fin I → ℕ}

/-- The pool bound at a fixed sample point. -/
noncomputable def servicePoolBound (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) : ℝ :=
  ∑ p ∈ fam.pool, (|(p ω).1| + ∑ i, ((p ω).2 i : ℝ))

lemma servicePoolBound_nonneg (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) : 0 ≤ servicePoolBound fam ω :=
  Finset.sum_nonneg (fun p _ => add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)))

lemma psi_le_servicePoolBound (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) (y : Xstate) (j : Fin J)
    (k : ℕ) (hk : k < (Mrep.f y).1 j) :
    |(fam.Psi y j k ω).1| ≤ servicePoolBound fam ω ∧
      ∀ i, ((fam.Psi y j k ω).2 i : ℝ) ≤ servicePoolBound fam ω := by
  have hmem := fam.Psi_mem_pool y j k hk
  have hle : |(fam.Psi y j k ω).1| + ∑ i, ((fam.Psi y j k ω).2 i : ℝ) ≤ servicePoolBound fam ω :=
    Finset.single_le_sum (f := fun p : Ω → ℝ × (Fin I → ℕ) => |(p ω).1| + ∑ i, ((p ω).2 i : ℝ))
      (fun p _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _))) hmem
  have hs0 : 0 ≤ ∑ i, ((fam.Psi y j k ω).2 i : ℝ) :=
    Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  refine ⟨by linarith [abs_nonneg (fam.Psi y j k ω).1], fun i => ?_⟩
  have : ((fam.Psi y j k ω).2 i : ℝ) ≤ ∑ i, ((fam.Psi y j k ω).2 i : ℝ) :=
    Finset.single_le_sum (f := fun i => ((fam.Psi y j k ω).2 i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  linarith [abs_nonneg (fam.Psi y j k ω).1]

lemma N0_le_kappa (fam : SPNProcessFamily Mrep sd dat E v φ) {κ : ℕ}
    (hκ : ∀ x (t : ℝ) ω j, fam.Nx x t ω j ≤ κ) (ω : Ω) (y : Xstate) (j : Fin J) :
    (Mrep.f y).1 j ≤ κ := by
  have h := (fam.relations y).N_init ω
  have := hκ y 0 ω j
  rw [h] at this
  exact this

private theorem service_walk_affine_bound (fam : SPNProcessFamily Mrep sd dat E v φ)
    (ω : Ω) (j : Fin J) (m : ℝ)
    (h215 : Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (𝓝 m))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Xstate) (n : ℕ), |spnV fam x j n ω - m * n| ≤ ε * n + C := by
  let V (k : ℕ) := ∑ ℓ ∈ Finset.range k, v j ℓ ω
  have hcenter : Tendsto (fun n : ℕ => (V n - m*n)/n) atTop (𝓝 0) := by
    have h := h215.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => m) atTop (𝓝 m))
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change V n / n - m = (V n - m*n) / n
    rw [sub_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hn.ne')]
  obtain ⟨C,hC⟩ := fcfs_lin_bound hcenter hε
  obtain ⟨κ,hκ⟩ := fam.service_bound
  let P := servicePoolBound fam ω
  have hP : 0 ≤ P := servicePoolBound_nonneg fam ω
  refine ⟨max 0 C + (κ:ℝ)*(P+|m|),by positivity,?_⟩
  intro x n
  let d := (Mrep.f x).1 j
  have hd := N0_le_kappa fam hκ ω x j
  let A := ∑ k ∈ Finset.range (min n d), (fam.Psi x j k ω).1
  have hA : |A| ≤ (κ:ℝ)*P := by
    calc
      _ ≤ ∑ k ∈ Finset.range (min n d), |(fam.Psi x j k ω).1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (min n d), P := Finset.sum_le_sum (fun k hk =>
        (psi_le_servicePoolBound fam ω x j k (lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_right _ _))).1)
      _ = (min n d : ℕ) * P := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((min_le_right _ _).trans hd)) hP
  have he : spnV fam x j n ω = A+V (n-d) := by
    unfold spnV delayedWalk
    rw [fcfs_sum_delayedTerm_split (Mrep.f x).1 (fam.Psi x) v φ j ω Prod.fst n]
  have hdn : (min n d : ℕ) + (n-d) = n := by omega
  have hdc : ((min n d : ℕ):ℝ) + ((n-d:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast hdn
  have hlin : |V (n-d)-m*((n-d:ℕ):ℝ)| ≤ ε*n+max 0 C := by
    exact (hC (n-d)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le _ _)) hε.le) (le_max_right _ _))
  have hb : |m*((min n d:ℕ):ℝ)| ≤ |m| *(κ:ℝ) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ ((min n d:ℕ):ℝ) from Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((min_le_right _ _).trans hd)) (abs_nonneg _)
  rw [he,show A+V (n-d)-m*n = (A + (V (n-d)-m*((n-d:ℕ):ℝ))) - m*((min n d:ℕ):ℝ) by
    rw [← hdc]; ring]
  calc
    _ ≤ |A + (V (n-d)-m*((n-d:ℕ):ℝ))| + |m*((min n d:ℕ):ℝ)| := abs_sub _ _
    _ ≤ ((κ:ℝ)*P+(ε*n+max 0 C))+(|m| * (κ:ℝ)) :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hA hlin)) hb
    _ = _ := by ring

private theorem service_max_affine_bound (fam : SPNProcessFamily Mrep sd dat E v φ)
    (ω : Ω) (j : Fin J)
    (h638 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Xstate) (n : ℕ),
      0 ≤ delayedMax (Mrep.f x).1 (fam.Psi x) v φ j n ω ∧
      delayedMax (Mrep.f x).1 (fam.Psi x) v φ j n ω ≤ ε*n+C := by
  let Mv (n : ℕ) := ⨆ ℓ ∈ Finset.range n, v j ℓ ω
  have hm : Tendsto (fun n : ℕ => Mv n / n) atTop (𝓝 0) := by
    simpa only [Mv, inv_mul_eq_div] using h638
  obtain ⟨C,hC⟩ := fcfs_lin_bound hm hε
  let P := servicePoolBound fam ω
  have hP : 0 ≤ P := servicePoolBound_nonneg fam ω
  refine ⟨max 0 C+P,by positivity,fun x n => ⟨fcfs_biSup_nonneg _ _,?_⟩⟩
  unfold delayedMax
  apply fcfs_biSup_le _ _ (by positivity)
  intro k hk
  unfold delayedTerm
  split_ifs with h
  · have hh := (psi_le_servicePoolBound fam ω x j k h).1
    have hδ : 0 ≤ ε*(n:ℝ) := by positivity
    linarith [le_abs_self (fam.Psi x j k ω).1,le_max_left (0:ℝ) C]
  · have hL : v j (k-(Mrep.f x).1 j) ω ≤ Mv n :=
      fcfs_le_biSup (fun l => v j l ω) ((Nat.sub_le _ _).trans_lt hk)
    linarith [le_abs_self (Mv n),hC n,le_max_right (0:ℝ) C]

private theorem effort_completion_affine_error (fam : SPNProcessFamily Mrep sd dat E v φ)
    (ω : Ω) (j : Fin J) (m : ℝ) (hm : 0 < m)
    (h215 : Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (𝓝 m))
    (h638 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Xstate) (t : ℝ), 0 ≤ t →
      |fam.T x t ω j - m*(fam.F x t ω j:ℝ)| ≤ ε*(fam.F x t ω j:ℝ)+C := by
  obtain ⟨κ,hκ⟩ := fam.service_bound
  let e := ε / ((κ:ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e*((κ:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  have heε : e ≤ ε := by nlinarith [show 0 ≤ e*(κ:ℝ) by positivity]
  obtain ⟨A,hA,hV⟩ := service_walk_affine_bound fam ω j m h215 e he
  obtain ⟨B,hB,hM⟩ := service_max_affine_bound fam ω j h638 e he
  refine ⟨A + (κ:ℝ)*(m+e) + (κ:ℝ)*(e*(κ:ℝ)+B),by positivity,?_⟩
  intro x t ht
  let F := fam.F x t ω j
  let N := fam.Nx x t ω j
  let T := fam.T x t ω j
  have hN : (N:ℝ) ≤ κ := Nat.cast_le.2 (hκ x t ω j)
  have hNr : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hFr : 0 ≤ (F:ℝ) := Nat.cast_nonneg _
  have hbound := (fam.relations x).effort_completions t ω j ht
  change spnV fam x j F ω - (N:ℝ)*delayedMax (Mrep.f x).1 (fam.Psi x) v φ j (F+N) ω
      ≤ T ∧ T ≤ spnV fam x j (F+N) ω at hbound
  have hfirst := (abs_le.1 (hV x F)).1
  have hlast := (abs_le.1 (hV x (F+N))).2
  have hmax := (hM x (F+N)).2
  push_cast at hlast hmax
  have hc : (N:ℝ)*delayedMax (Mrep.f x).1 (fam.Psi x) v φ j (F+N) ω
      ≤ (κ:ℝ)*(e*((F:ℝ)+(κ:ℝ))+B) := by
    calc
      _ ≤ (N:ℝ)*(e*((F:ℝ)+(N:ℝ))+B) := mul_le_mul_of_nonneg_left hmax hNr
      _ ≤ _ := by gcongr
  have hidentity : e*(F:ℝ) + (κ:ℝ)*e*(F:ℝ) = ε*(F:ℝ) := by
    rw [← he']
    ring
  change |T - m*(F:ℝ)| ≤ ε*(F:ℝ) + _
  apply abs_le.2
  constructor
  · nlinarith only [hfirst,hc,hbound.1,hidentity,show 0 ≤ (κ:ℝ)*(m+e) by positivity]
  · have h₁ := mul_le_mul_of_nonneg_left hN (show 0 ≤ m+e by positivity)
    have h₂ := mul_le_mul_of_nonneg_right heε hFr
    nlinarith only [hlast,hbound.2,h₁,h₂,show 0 ≤ (κ:ℝ)*(e*(κ:ℝ)+B) by positivity]

/-- Lemma 6.8 with the positive service mean supplied by Assumption 2.1 of the book. -/
theorem scaled_completion_effort_error_tendsto_zero
    (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) (j : Fin J)
    (hm : 0 < dat.m j)
    (h215 : Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (𝓝 (dat.m j)))
    (h638 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (𝓝 0))
    (x : ℕ → Xstate) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n*t) ω j -
      dat.m j * ((r n)⁻¹ * (fam.F (x n) (r n*t) ω j : ℝ))) atTop (𝓝 0) := by
  let F (n : ℕ) := (fam.F (x n) (r n*t) ω j : ℝ)
  let T (n : ℕ) := fam.T (x n) (r n*t) ω j
  let m := dat.m j
  obtain ⟨k,hk⟩ := sd.A_col_nonzero j
  have hA : sd.A k j = 1 := hk
  have hcap (n : ℕ) (hn : 0 < r n) : T n ≤ sd.b k * (r n*t) := by
    rcases eq_or_lt_of_le ht with h|h
    · simpa [T,← h,(fam.relations (x n)).T_init ω]
    · have htime := mul_pos hn h
      have hTc := (fam.relations (x n)).T_capacity ω 0 (r n*t) k le_rfl htime
      have hT0 := (fam.relations (x n)).T_init ω
      rw [hT0] at hTc
      simp only [Pi.zero_apply,sub_zero] at hTc
      have hnon (l : Fin J) : 0 ≤ fam.T (x n) (r n*t) ω l := by
        have hh := (fam.relations (x n)).T_mono ω l htime.le
        simpa [hT0] using hh
      calc
        T n = sd.A k j * fam.T (x n) (r n*t) ω j := by simp [T,hA]
        _ ≤ ∑ l, sd.A k l * fam.T (x n) (r n*t) ω l :=
          Finset.single_le_sum (fun l _ => mul_nonneg
            (by rcases sd.A_binary k l with hl|hl <;> simp [hl]) (hnon l)) (Finset.mem_univ _)
        _ ≤ _ := hTc
  obtain ⟨C,hC,hE⟩ := effort_completion_affine_error fam ω j m hm h215 h638 (m/2) (by positivity)
  let B := (sd.b k*t+C)/(m/2)
  have hB : 0 ≤ B := div_nonneg (add_nonneg (mul_nonneg (sd.b_pos k).le ht) hC) (by positivity)
  have hFbound : ∀ᶠ n in atTop, F n / r n ≤ B := by
    filter_upwards [hr.eventually_ge_atTop 1] with n hn
    have hr' : 0 < r n := zero_lt_one.trans_le hn
    have hbig := (abs_le.1 (hE (x n) (r n*t) (mul_nonneg hr'.le ht))).1
    change -((m/2)*F n+C) ≤ T n-m*F n at hbig
    apply (div_le_iff₀ hr').2
    have hC' := mul_le_mul_of_nonneg_left hn hC
    have h₁ : (m/2)*F n ≤ (sd.b k*t+C)*r n := by nlinarith [hcap n hr']
    have hB' : (m/2)*B = sd.b k*t+C := by
      dsimp [B]
      exact mul_div_cancel₀ _ (show (m/2:ℝ) ≠ 0 by positivity)
    apply (mul_le_mul_iff_right₀ (show 0 < m/2 by positivity)).1
    nlinarith only [h₁,congrArg (fun y => y * r n) hB']
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε/(2*(B+1))
  have he : 0 < e := by dsimp [e]; positivity
  have heB : e*B ≤ ε/2 := by
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 2*(B+1) by positivity)).2
    nlinarith
  obtain ⟨D,hD,herr⟩ := effort_completion_affine_error fam ω j m hm h215 h638 e he
  filter_upwards [hFbound,hr.eventually_gt_atTop (2*D/ε+1)] with n hF hn
  have hLo : 0 ≤ 2*D/ε := by positivity
  have hr' : 0 < r n := by linarith
  have h := herr (x n) (r n*t) (mul_nonneg hr'.le ht)
  change |T n-m*F n| ≤ e*F n+D at h
  rw [Real.dist_eq,sub_zero]
  change |(r n)⁻¹*T n-m*((r n)⁻¹*F n)| < ε
  rw [show (r n)⁻¹*T n-m*((r n)⁻¹*F n) = (T n-m*F n)/r n by ring,
    abs_div,abs_of_pos hr']
  have hD' : D / r n < ε/2 := by
    apply (div_lt_iff₀ hr').2
    have hh : 2*D < r n*ε := (div_lt_iff₀ hε).1 ((lt_add_one _).trans hn)
    linarith
  calc
    _ ≤ (e*F n+D)/r n := div_le_div_of_nonneg_right h hr'.le
    _ = e*(F n/r n)+D/r n := by rw [add_div,mul_div_assoc]
    _ < ε := by linarith [(mul_le_mul_of_nonneg_left hF he.le).trans heB]

end
/-- Lemma 6.8 with positive service means, Dai & Harrison p. 116 (PDF p. 132): fix `ω` at which the SLLN (2.15) for service
times and the negligibility condition (6.38) both hold. For an arbitrary sequence of initial
states `{xₙ}` and an arbitrary sequence of scaling parameters `{rₙ} ⊂ ℝ_{≥0}` with `rₙ → ∞`, and
each `t ≥ 0`: `lim_{n→∞} (1/rₙ) F^{xₙ}_j(rₙt,ω)` exists iff `lim_{n→∞} (1/rₙ) T^{xₙ}_j(rₙt,ω)`
exists (6.41)-(6.42); furthermore, denoting by `F̂_j(t)`, `T̂_j(t)` the limits when they exist,
`m_j F̂_j(t) = T̂_j(t)` (6.43). -/
theorem fluid_limit_F_T_equivalence_pos
    {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K}
    {dat : FluidEquationData I J K} {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ}
    {φ : Fin J → ℕ → Ω → Fin I → ℕ} (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω)
    (hm : ∀ j, 0 < dat.m j)
    (h215 :
      ∀ j, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (nhds (dat.m j)))
    (h638 :
      ∀ j, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop
        (nhds 0))
    (x : ℕ → Xstate) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (t : ℝ) (ht : 0 ≤ t) (j : Fin J) :
    ((∃ Fhj : ℝ, Tendsto (fun n => (r n)⁻¹ * (fam.F (x n) (r n * t) ω j : ℝ)) atTop (nhds Fhj)) ↔
     (∃ Thj : ℝ, Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n * t) ω j) atTop (nhds Thj))) ∧
    (∀ Fhj Thj : ℝ,
      Tendsto (fun n => (r n)⁻¹ * (fam.F (x n) (r n * t) ω j : ℝ)) atTop (nhds Fhj) →
      Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n * t) ω j) atTop (nhds Thj) →
      dat.m j * Fhj = Thj) := by
  let F (n : ℕ) := (r n)⁻¹ * (fam.F (x n) (r n*t) ω j:ℝ)
  let T (n : ℕ) := (r n)⁻¹ * fam.T (x n) (r n*t) ω j
  let m := dat.m j
  have hErr : Tendsto (fun n => T n-m*F n) atTop (nhds 0) :=
    scaled_completion_effort_error_tendsto_zero fam ω j (hm j) (h215 j) (h638 j) x r hr t ht
  change ((∃ f : ℝ, Tendsto F atTop (nhds f)) ↔ (∃ e : ℝ, Tendsto T atTop (nhds e))) ∧
    ∀ (f e : ℝ), Tendsto F atTop (nhds f) → Tendsto T atTop (nhds e) → m*f=e
  have hTF {f : ℝ} (h : Tendsto F atTop (nhds f)) : Tendsto T atTop (nhds (m*f)) := by
    have hh := hErr.add (h.const_mul m)
    rw [zero_add] at hh
    exact hh.congr' (Eventually.of_forall (fun n => sub_add_cancel _ _))
  refine ⟨⟨fun ⟨f,h⟩ => ⟨m*f,hTF h⟩, fun ⟨e,h⟩ => ⟨e/m,?_⟩⟩,
    fun f e hf he => tendsto_nhds_unique (hTF hf) he⟩
  have hh := h.sub hErr
  rw [sub_zero] at hh
  apply (hh.div_const m).congr'
  filter_upwards with n
  change (T n-(T n-m*F n))/m = F n
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ (hm j).ne']



end ProcessingNetworks.FluidStability


namespace ProcessingNetworks.FluidStability

open MeasureTheory ProbabilityTheory Filter Topology ProcessingNetworks.Stability

section
variable {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K} {dat : FluidEquationData I J K}
    {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ} {φ : Fin J → ℕ → Ω → Fin I → ℕ}

/-- The sequential compactness statement used in the proof of (6.59), at a fixed sample point.
The witness must belong to the given set of initial states and use the fixed sample point. -/
def FluidSubsequenceAt (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) : Prop :=
  ∀ C : Set Xstate, ¬ BddAbove (spnSize Mrep '' C) →
    ∃ (x : ℕ → Xstate) (Dh : ℝ → Fin I → ℝ) (Fh Th : ℝ → Fin J → ℝ) (Zh : ℝ → Fin I → ℝ),
      (∀ n, x n ∈ C) ∧
      Continuous Dh ∧ Continuous Fh ∧ Continuous Th ∧ Continuous Zh ∧
      Tendsto (fun n => spnSize Mrep (x n)) atTop atTop ∧
      UOCConverges
        (fun n t i => (spnSize Mrep (x n))⁻¹ * (fam.D (x n) (spnSize Mrep (x n)*t) ω i:ℝ)) Dh ∧
      UOCConverges
        (fun n t j => (spnSize Mrep (x n))⁻¹ * (fam.F (x n) (spnSize Mrep (x n)*t) ω j:ℝ)) Fh ∧
      UOCConverges
        (fun n t j => (spnSize Mrep (x n))⁻¹ * fam.T (x n) (spnSize Mrep (x n)*t) ω j) Th ∧
      UOCConverges
        (fun n t i => (spnSize Mrep (x n))⁻¹ * (fam.Zx (x n) (spnSize Mrep (x n)*t) ω i:ℝ)) Zh

theorem uoc_tendsto_at {d : ℕ} {f : ℕ → ℝ → Fin d → ℝ} {g : ℝ → Fin d → ℝ}
    (h : UOCConverges f g) (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
    Tendsto (fun n => f n t i) atTop (𝓝 (g t i)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Nb,hNb⟩ := h t ht ε hε
  exact ⟨Nb,fun n hn => by simpa [Real.dist_eq] using hNb n hn t ⟨ht,le_rfl⟩ i⟩

/-- Dai–Harrison (6.59), with its pathwise compactness premise explicit. -/
theorem fluid_limit_stability_drain (fam : SPNProcessFamily Mrep sd dat E v φ) (hfl : FluidLimitStable fam) :
    ∃ h : ℝ, 0 < h ∧ ∀ ω, FluidSubsequenceAt fam ω → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ x, R ≤ spnSize Mrep x →
        (spnSize Mrep x)⁻¹ * ∑ i, (fam.Zx x (spnSize Mrep x*h) ω i:ℝ) < ε := by
  obtain ⟨h,hh,hstable⟩ := hfl
  refine ⟨h,hh,?_⟩
  intro ω hcompact ε hε
  let C := {x : Xstate | ε ≤ (spnSize Mrep x)⁻¹ * ∑ i, (fam.Zx x (spnSize Mrep x*h) ω i:ℝ)}
  by_contra! hbad
  have hC : ¬ BddAbove (spnSize Mrep '' C) := by
    rintro ⟨R,hR⟩
    obtain ⟨x,hx,hxb⟩ := hbad (R+1)
    have hle := hR (Set.mem_image_of_mem _ (show x ∈ C from hxb))
    linarith
  obtain ⟨x,Dh,Fh,Th,Zh,hx,hDc,hFc,hTc,hZc,hsize,hD,hF,hT,hZ⟩ := hcompact C hC
  let a (n : ℕ) := spnSize Mrep (x n)
  have hZsum (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n => (a n)⁻¹ * ∑ i, (fam.Zx (x n) (a n*t) ω i:ℝ))
        atTop (𝓝 (∑ i, Zh t i)) := by
    simp_rw [Finset.mul_sum]
    exact tendsto_finsetSum _ (fun i _ => uoc_tendsto_at hZ t ht i)
  have hnorm : ∑ i, Zh 0 i = 1 := by
    apply tendsto_nhds_unique (hZsum 0 le_rfl)
    apply tendsto_const_nhds.congr'
    filter_upwards [hsize.eventually_gt_atTop 0] with n hn
    simp only [mul_zero,(fam.relations (x n)).Z_init ω]
    change 1 = (a n)⁻¹ * a n
    exact (inv_mul_cancel₀ (ne_of_gt hn)).symm
  have hlimit : FluidLimitPath fam Dh Fh Th Zh := ⟨hDc,hFc,hTc,hZc,ω,x,hsize,hD,hF,hT,hZ⟩
  have hz : Zh h = 0 := hstable Dh Fh Th Zh hlimit h (by rw [hnorm,mul_one])
  have hsum := hZsum h hh.le
  simp only [hz,Pi.zero_apply,Finset.sum_const_zero] at hsum
  have hh' := hsum.eventually_lt_const hε
  obtain ⟨n,hn⟩ := hh'.exists
  exact (not_lt_of_ge (show ε ≤ _ from hx n)) hn

end
end ProcessingNetworks.FluidStability


namespace ProcessingNetworks.FluidStability

open MeasureTheory ProbabilityTheory Filter Topology ProcessingNetworks.Stability

-- The moving-index estimates follow Shuze Chen's accepted FCFS proof.
private lemma local_affine_bound {e : ℕ → ℝ} (he : Tendsto (fun k : ℕ => e k / k) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ k : ℕ, |e k| ≤ ε * k + C := by
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp he) ε hε
  refine ⟨∑ k ∈ Finset.range (K+1), |e k|, fun k => ?_⟩
  have hC : 0 ≤ ∑ k ∈ Finset.range (K+1), |e k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hk : k ≤ K
  · have : |e k| ≤ ∑ k ∈ Finset.range (K+1), |e k| :=
      Finset.single_le_sum (f := fun k => |e k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have : 0 ≤ ε * k := by positivity
    linarith
  · push Not at hk
    have h1 := hK k hk.le
    rw [Real.dist_eq, sub_zero] at h1
    have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos] at h1
    linarith

lemma fcfs_comp_div {a : ℕ → ℝ} {p : ℝ} (ha : Tendsto (fun k : ℕ => a k / k) atTop (nhds p))
    {m : ℕ → ℕ} {s : ℕ → ℝ} {f : ℝ} (hs : Tendsto s atTop atTop)
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (nhds f)) :
    Tendsto (fun n => a (m n) / s n) atTop (nhds (p * f)) := by
  set e : ℕ → ℝ := fun k => a k - p * k with he_def
  have he : Tendsto (fun k : ℕ => e k / k) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => a k / k - p) atTop (nhds (p - p)) :=
      ha.sub tendsto_const_nhds
    rw [sub_self] at h0
    apply h0.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k:ℝ) ≠ 0 := by positivity
    simp only [he_def]
    field_simp
  have key : Tendsto (fun n => e (m n) / s n) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hf1 : 0 < |f| + 1 := by positivity
    set ε := δ / (2 * (|f| + 1)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨C, hC⟩ := local_affine_bound he hε
    have h1 : ∀ᶠ n in atTop, (m n : ℝ) / s n < |f| + 1 :=
      hm.eventually (gt_mem_nhds (by linarith [le_abs_self f]))
    have h2 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
    have h3 : ∀ᶠ n in atTop, 2 * |C| / δ + 1 ≤ s n := hs.eventually_ge_atTop _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and h3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hm1, hs2, hs3⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs2, div_lt_iff₀ hs2]
    have hb := hC (m n)
    have hmn : (m n : ℝ) < (|f| + 1) * s n := (div_lt_iff₀ hs2).mp hm1
    have hCs : |C| < δ / 2 * s n := by
      have : 2 * |C| / δ < s n := by linarith
      rw [div_lt_iff₀ hδ] at this
      linarith
    have hεm : ε * (m n) ≤ δ / 2 * s n := by
      have : ε * (|f| + 1) = δ / 2 := by rw [hεdef]; field_simp
      calc ε * (m n) ≤ ε * ((|f| + 1) * s n) := by
              exact mul_le_mul_of_nonneg_left hmn.le hε.le
        _ = δ / 2 * s n := by rw [← mul_assoc, this]
    linarith [le_abs_self C]
  have : Tendsto (fun n => p * ((m n : ℝ) / s n) + e (m n) / s n) atTop (nhds (p * f + 0)) :=
    (hm.const_mul p).add key
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  simp only [he_def]
  field_simp
  ring

/-- Index perturbation by a bounded amount does not change the scaled limit. -/
lemma fcfs_idx_perturb {m m' : ℕ → ℕ} {s : ℕ → ℝ} {f : ℝ} {κ : ℝ} (hs : Tendsto s atTop atTop)
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (nhds f))
    (hb : ∀ n, |(m' n : ℝ) - m n| ≤ κ) :
    Tendsto (fun n => (m' n : ℝ) / s n) atTop (nhds f) := by
  have hd : Tendsto (fun n => ((m' n : ℝ) - m n) / s n) atTop (nhds 0) := by
    have hinv : Tendsto (fun n => (s n)⁻¹) atTop (nhds 0) := hs.inv_tendsto_atTop
    have hk : Tendsto (fun n => κ * (s n)⁻¹) atTop (nhds 0) := by
      simpa using hinv.const_mul κ
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ hk
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    rw [abs_div, abs_of_pos hn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hb n) (inv_nonneg.mpr hn.le)
  have := hm.add hd
  rw [add_zero] at this
  apply this.congr'
  filter_upwards with n
  ring

/-- A bounded sequence divided by `s → ∞` tends to `0`. -/
lemma fcfs_bdd_div {c : ℕ → ℝ} {s : ℕ → ℝ} {C : ℝ} (hs : Tendsto s atTop atTop)
    (hc : ∀ n, |c n| ≤ C) : Tendsto (fun n => c n / s n) atTop (nhds 0) := by
  have hinv : Tendsto (fun n => (s n)⁻¹) atTop (nhds 0) := hs.inv_tendsto_atTop
  have hk : Tendsto (fun n => C * (s n)⁻¹) atTop (nhds 0) := by
    simpa using hinv.const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ hk
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  rw [abs_div, abs_of_pos hn, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hc n) (inv_nonneg.mpr hn.le)

lemma fcfs_split_limit {a : ℕ → ℝ} {p : ℝ} (ha : Tendsto (fun k : ℕ => a k / k) atTop (nhds p))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {idx off : ℕ → ℕ} {L : ℝ}
    (hidx : Tendsto (fun n => (idx n : ℝ) / s n) atTop (nhds L)) {κ : ℕ} (hoff : ∀ n, off n ≤ κ)
    {init : ℕ → ℝ} {C : ℝ} (hinit : ∀ n, |init n| ≤ C) :
    Tendsto (fun n => (init n + a (idx n - off n)) / s n) atTop (nhds (p * L)) := by
  have h1 : Tendsto (fun n => ((idx n - off n : ℕ) : ℝ) / s n) atTop (nhds L) := by
    refine fcfs_idx_perturb (κ := κ) hs hidx (fun n => ?_)
    have := hoff n
    rcases le_total (off n) (idx n) with h | h
    · rw [Nat.cast_sub h]
      rw [show ((idx n : ℝ) - off n - idx n) = -(off n : ℝ) by ring, abs_neg, Nat.abs_cast]
      exact_mod_cast this
    · rw [Nat.sub_eq_zero_of_le h]
      simp only [Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
      exact_mod_cast h.trans this
  have h2 := fcfs_comp_div ha hs h1
  have h3 := fcfs_bdd_div hs hinit
  have := h3.add h2
  rw [zero_add] at this
  apply this.congr'
  filter_upwards with n
  ring

section
variable {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K} {dat : FluidEquationData I J K}
    {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ} {φ : Fin J → ℕ → Ω → Fin I → ℕ}

/-- Limit of the scaled cumulative output along an index sequence. -/
private lemma scaled_cumulativeOutput (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) (x : ℕ → Xstate)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (j : Fin J) (i : Fin I) {p : ℝ}
    (hslln : Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, (φ j ℓ ω i : ℝ)) / n) atTop (nhds p))
    {idx : ℕ → ℕ} {L : ℝ} (hidx : Tendsto (fun n => (idx n : ℝ) / s n) atTop (nhds L)) :
    Tendsto (fun n => ((cumulativeOutput (Mrep.f (x n)).1 (fam.Psi (x n)) v φ j (idx n) ω i : ℕ)
      : ℝ) / s n) atTop (nhds (p * L)) := by
  obtain ⟨κ, hκ⟩ := fam.service_bound
  have hoff : ∀ n, (Mrep.f (x n)).1 j ≤ κ := fun n => N0_le_kappa fam hκ ω (x n) j
  have key := fcfs_split_limit hslln hs hidx hoff
    (init := fun n => ∑ k ∈ Finset.range (min (idx n) ((Mrep.f (x n)).1 j)),
      ((fam.Psi (x n) j k ω).2 i : ℝ)) (C := κ * servicePoolBound fam ω) (fun n => by
        rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))]
        calc _ ≤ ∑ k ∈ Finset.range (min (idx n) ((Mrep.f (x n)).1 j)), servicePoolBound fam ω :=
                Finset.sum_le_sum (fun k hk => (psi_le_servicePoolBound fam ω (x n) j k
                  (by simp only [Finset.mem_range] at hk; omega)).2 i)
          _ = (min (idx n) ((Mrep.f (x n)).1 j) : ℕ) * servicePoolBound fam ω := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ κ * servicePoolBound fam ω := by
                apply mul_le_mul_of_nonneg_right _ (servicePoolBound_nonneg fam ω)
                exact_mod_cast (min_le_right _ _).trans (hoff n))
  apply key.congr'
  filter_upwards with n
  congr 1
  unfold cumulativeOutput
  push_cast
  rw [fcfs_sum_delayedTerm_split (Mrep.f (x n)).1 (fam.Psi (x n)) v φ j ω
    (fun q => ((q.2 i : ℕ) : ℝ)) (idx n)]

private theorem uoc_of_monotone_pointwise {d : ℕ} (f : ℕ → ℝ → Fin d → ℝ) (g : ℝ → Fin d → ℝ)
    (hf : ∀ n i, MonotoneOn (fun t => f n t i) (Set.Ici 0)) (hg : Continuous g)
    (hpt : ∀ t, 0 ≤ t → ∀ i, Tendsto (fun n => f n t i) atTop (𝓝 (g t i))) :
    UOCConverges f g := by
  intro T hT ε hε
  have hh (i : Fin d) := ChenWhitt93.JumpDiffusion.monotone_uoc_of_pointwise
    (fun n t => f n t i) (fun t => g t i) (fun n => hf n i)
    ((continuous_apply i).comp hg).continuousOn (fun t ht => hpt t ht i) T ε hε
  have hN : ∀ᶠ n in atTop, ∀ i : Fin d, ∀ t ∈ Set.Icc (0:ℝ) T, ‖f n t i-g t i‖ < ε :=
    eventually_all.2 hh
  obtain ⟨Nb,hNb⟩ := eventually_atTop.1 hN
  exact ⟨Nb,fun n hn t ht i => by simpa [Real.norm_eq_abs] using hNb n hn i t ht⟩

/-- The pathwise compactness part of Theorem 6.5. The SLLNs concern the same arrivals
and processing variables used by the family, and each mean service time is positive. -/
theorem fluid_subsequence_of_sllns (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω)
    (hm : ∀ j, 0 < dat.m j)
    (hE_mono : ∀ i, Monotone fun t => E i t ω)
    (h214 : ∀ i, Tendsto (fun t : ℝ => (E i t ω:ℝ) / t) atTop (𝓝 (dat.lam i)))
    (h215 : ∀ j, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (𝓝 (dat.m j)))
    (hφ : ∀ j i, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, (φ j ℓ ω i:ℝ)) / n)
      atTop (𝓝 (dat.Γ i j)))
    (h638 : ∀ j, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (𝓝 0)) :
    FluidSubsequenceAt fam ω := by
  intro C hC
  obtain ⟨x,Th,z₀,hx,hs,hTc,_,hT,hz₀⟩ := fluid_limit_compactness fam ω C hC
  let s (n : ℕ) := spnSize Mrep (x n)
  have hs0 (n : ℕ) : 0 ≤ s n := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let Fh (t : ℝ) (j : Fin J) := Th t j / dat.m j
  let Dh (t : ℝ) (i : Fin I) := ∑ j, sd.B i j * Fh t j
  let Ah (t : ℝ) (i : Fin I) := z₀ i + dat.lam i*t + ∑ j, dat.Γ i j * Fh t j
  let Zh (t : ℝ) (i : Fin I) := Ah t i-Dh t i
  let f (n : ℕ) (t : ℝ) (j : Fin J) := (s n)⁻¹ * (fam.F (x n) (s n*t) ω j:ℝ)
  let d (n : ℕ) (t : ℝ) (i : Fin I) := (s n)⁻¹ * (fam.D (x n) (s n*t) ω i:ℝ)
  let a (n : ℕ) (t : ℝ) (i : Fin I) := (s n)⁻¹ *
    ((fam.Zx (x n) 0 ω i:ℝ) + (E i (s n*t) ω:ℝ) +
      ∑ j, (cumulativeOutput (Mrep.f (x n)).1 (fam.Psi (x n)) v φ j
        (fam.F (x n) (s n*t) ω j) ω i:ℝ))
  have hFc : Continuous Fh := continuous_pi (fun j => ((continuous_apply j).comp hTc).div_const _)
  have hDc : Continuous Dh := continuous_pi (fun i => continuous_finsetSum _ (fun j _ =>
    ((continuous_apply j).comp hFc).const_mul _))
  have hAc : Continuous Ah := by
    apply continuous_pi
    intro i
    exact ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp hFc).const_mul _)))
  have hZc : Continuous Zh := hAc.sub hDc
  have hptF (t : ℝ) (ht : 0 ≤ t) (j : Fin J) :
      Tendsto (fun n => f n t j) atTop (𝓝 (Fh t j)) := by
    have hTerr := scaled_completion_effort_error_tendsto_zero fam ω j (hm j) (h215 j) (h638 j) x s hs t ht
    have hTpt := uoc_tendsto_at hT t ht j
    have he := hTpt.sub hTerr
    simp only [sub_zero] at he
    apply (he.div_const (dat.m j)).congr'
    filter_upwards with n
    change ((s n)⁻¹ * fam.T (x n) (s n*t) ω j -
      ((s n)⁻¹ * fam.T (x n) (s n*t) ω j - dat.m j*f n t j)) / dat.m j = f n t j
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ (hm j).ne']
  have hFm (n : ℕ) (j : Fin J) : Monotone (fun t => f n t j) := by
    intro u t hut
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (hs0 n))
    exact Nat.cast_le.2 ((fam.relations (x n)).F_mono ω j (mul_le_mul_of_nonneg_left hut (hs0 n)))
  have hF := uoc_of_monotone_pointwise f Fh (fun n j => (hFm n j).monotoneOn _) hFc hptF
  have hd_eq (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (i : Fin I) : d n t i = ∑ j, sd.B i j * f n t j := by
    unfold d f
    rw [(fam.relations (x n)).departures _ ω i (mul_nonneg (hs0 n) ht),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hD := uoc_of_monotone_pointwise d Dh (fun n i u hu t ht hut => by
    change d n u i ≤ d n t i
    rw [hd_eq n u hu,hd_eq n t ht]
    apply Finset.sum_le_sum
    intro j hj
    have hb : 0 ≤ sd.B i j := by rcases sd.B_binary i j with h|h <;> simp [h]
    exact mul_le_mul_of_nonneg_left (hFm n j hut) hb) hDc (fun t ht i => by
      apply (tendsto_finsetSum _ (fun j _ => (hptF t ht j).const_mul (sd.B i j))).congr'
      filter_upwards with n
      exact (hd_eq n t ht i).symm)
  have hApt (t : ℝ) (ht : 0 ≤ t) (i : Fin I) : Tendsto (fun n => a n t i) atTop (𝓝 (Ah t i)) := by
    have hz0 := (continuous_apply i).continuousAt.tendsto.comp hz₀
    have hArrival : Tendsto (fun n => (s n)⁻¹*(E i (s n*t) ω:ℝ)) atTop (𝓝 (dat.lam i*t)) := by
      rcases ht.eq_or_lt with ht'|ht'
      · subst t
        simp only [mul_zero]
        simpa only [Function.comp_def,zero_mul,s] using ((tendsto_inv_atTop_zero.comp hs).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (E i 0 ω:ℝ)) atTop (𝓝 (E i 0 ω:ℝ))))
      · have hst : Tendsto (fun n => s n*t) atTop atTop := hs.atTop_mul_const ht'
        apply (((h214 i).comp hst).mul_const t).congr'
        filter_upwards [hs.eventually_gt_atTop 0] with n hn
        simp only [Function.comp_def]
        field_simp [ht'.ne']
    have hroute (j : Fin J) :
        Tendsto (fun n => (s n)⁻¹ *
            (cumulativeOutput (Mrep.f (x n)).1 (fam.Psi (x n)) v φ j
              (fam.F (x n) (s n*t) ω j) ω i:ℝ))
          atTop (𝓝 (dat.Γ i j * Fh t j)) := by
      have h : Tendsto (fun n => (fam.F (x n) (s n*t) ω j:ℝ)/s n) atTop (𝓝 (Fh t j)) := by
        simpa only [f,inv_mul_eq_div] using hptF t ht j
      simpa only [inv_mul_eq_div] using scaled_cumulativeOutput fam ω x hs j i (hφ j i) h
    apply ((hz0.add hArrival).add (tendsto_finsetSum _ (fun j _ => hroute j))).congr'
    filter_upwards with n
    simp only [Function.comp_def,a,s,mul_add,Finset.mul_sum]
  have hAm (n : ℕ) (i : Fin I) : Monotone (fun t => a n t i) := by
    intro u t hut
    have hsut := mul_le_mul_of_nonneg_left hut (hs0 n)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (hs0 n))
    apply add_le_add (add_le_add_right (Nat.cast_le.2 (hE_mono i hsut)) _)
    apply Finset.sum_le_sum
    intro j hj
    apply Nat.cast_le.2
    unfold cumulativeOutput
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 ((fam.relations (x n)).F_mono ω j hsut))
      (fun _ _ _ => Nat.zero_le _)
  have hAuoc := uoc_of_monotone_pointwise a Ah (fun n i => (hAm n i).monotoneOn _) hAc hApt
  refine ⟨x,Dh,Fh,Th,Zh,hx,hDc,hFc,hTc,hZc,hs,hD,hF,hT,?_⟩
  intro T hT0 ε hε
  obtain ⟨k,hk⟩ := hAuoc T hT0 (ε/2) (by positivity)
  obtain ⟨l,hl⟩ := hD T hT0 (ε/2) (by positivity)
  refine ⟨max k l,fun n hn t ht i => ?_⟩
  have hbal := (fam.relations (x n)).buffer_contents (s n*t) ω i (mul_nonneg (hs0 n) ht.1)
  rw [← (fam.relations (x n)).Z_init ω] at hbal
  change |(s n)⁻¹*(fam.Zx (x n) (s n*t) ω i:ℝ)-(Ah t i-Dh t i)| < ε
  have he : (s n)⁻¹*(fam.Zx (x n) (s n*t) ω i:ℝ) = a n t i-d n t i := by
    rw [hbal]
    simp [a,d,mul_sub]
  rw [he,show a n t i-d n t i-(Ah t i-Dh t i)=(a n t i-Ah t i)-(d n t i-Dh t i) by ring]
  exact (abs_sub _ _).trans_lt (by
    have h₁ := hk n ((le_max_left _ _).trans hn) t ht i
    have h₂ := hl n ((le_max_right _ _).trans hn) t ht i
    change |d n t i-Dh t i| < ε/2 at h₂
    linarith)

end
end ProcessingNetworks.FluidStability

open ProcessingNetworks.FluidStability
open MeasureTheory ProbabilityTheory Filter Topology ProcessingNetworks.Stability

/-- Dai–Harrison (6.59). At every sample point satisfying the strong laws in Chapter 6,
fluid-limit stability forces the scaled buffer count to tend to zero as the initial size grows. -/
theorem solution
    {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K}
    {dat : FluidEquationData I J K} {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ}
    {φ : Fin J → ℕ → Ω → Fin I → ℕ} (fam : SPNProcessFamily Mrep sd dat E v φ)
    (hm : ∀ j, 0 < dat.m j) (hfl : FluidLimitStable fam) :
    ∃ h : ℝ, 0 < h ∧ ∀ ω : Ω,
      (∀ i, Monotone fun t => E i t ω) →
      (∀ i, Tendsto (fun t : ℝ => (E i t ω : ℝ) / t) atTop (nhds (dat.lam i))) →
      (∀ j, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (nhds (dat.m j))) →
      (∀ j i, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, (φ j ℓ ω i : ℝ)) / n)
        atTop (nhds (dat.Γ i j))) →
      (∀ j, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (nhds 0)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ spnSize Mrep x →
        (spnSize Mrep x)⁻¹ * ∑ i, (fam.Zx x (spnSize Mrep x * h) ω i : ℝ) < ε := by
  obtain ⟨h, hh, hDrain⟩ := fluid_limit_stability_drain fam hfl
  refine ⟨h, hh, ?_⟩
  intro ω hE_mono h214 h215 hφ h638
  exact hDrain ω (fluid_subsequence_of_sllns fam ω hm hE_mono h214 h215 hφ h638)

