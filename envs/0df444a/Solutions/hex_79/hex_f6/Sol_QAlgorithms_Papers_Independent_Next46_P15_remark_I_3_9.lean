-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P15.remark_I_3_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:03:03.210455+00:00
-- url     : https://prove2.me/submissions/79a32149-4cb1-4b44-98ec-86eef7e1aed8

import Definitions.hex_8d.hex_aa.Def_QAlgorithms_Papers_Independent_Next46_P15

noncomputable section

open Set Filter Topology
open scoped BigOperators ContDiff
open QAlgorithms.Papers.Independent.Next46.P15

universe u


namespace E275

def Q (E : Type*) [AddCommGroup E] [Module ℝ E] (q : Seminorm ℝ E) : Type _ := E

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (q : Seminorm ℝ E)

instance : AddCommGroup (Q E q) := inferInstanceAs (AddCommGroup E)
instance : Module ℝ (Q E q) := inferInstanceAs (Module ℝ E)

noncomputable instance : SeminormedAddCommGroup (Q E q) :=
  AddGroupSeminorm.toSeminormedAddCommGroup q.toAddGroupSeminorm

lemma Q_norm (x : Q E q) : ‖x‖ = q (show E from x) := rfl

noncomputable instance : NormedSpace ℝ (Q E q) where
  norm_smul_le a x := by
    show q (a • (show E from x)) ≤ ‖a‖ * q (show E from x)
    rw [map_smul_eq_mul]

end

/-- Mackey: a weakly bounded set is bounded for every continuous seminorm. -/
theorem mackey_seminorm {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (q : Seminorm ℝ E) (hq : Continuous q) (N : Set E)
    (hN : ∀ ell : E →L[ℝ] ℝ, ∃ C, ∀ x ∈ N, |ell x| ≤ C) : ∃ C, ∀ x ∈ N, q x ≤ C := by
  let g : N → (StrongDual ℝ (Q E q)) →L[ℝ] ℝ := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ (show Q E q from x.1))
  have hpt : ∀ φ : StrongDual ℝ (Q E q), ∃ C, ∀ i : N, ‖g i φ‖ ≤ C := by
    intro φ
    let ell : E →L[ℝ] ℝ :=
      { toFun := fun x => φ (show Q E q from x)
        map_add' := fun x y => φ.map_add (show Q E q from x) (show Q E q from y)
        map_smul' := fun a x => φ.map_smul a (show Q E q from x)
        cont := by
          rw [continuous_iff_continuousAt]
          intro x0
          have hb : ∀ x : E, |φ (show Q E q from x) - φ (show Q E q from x0)| ≤ ‖φ‖ * q (x - x0) := by
            intro x
            have := φ.le_opNorm (show Q E q from (x - x0))
            have e : φ (show Q E q from (x - x0)) = φ (show Q E q from x) - φ (show Q E q from x0) :=
              φ.map_sub (show Q E q from x) (show Q E q from x0)
            rw [e, Real.norm_eq_abs] at this
            exact this
          have h0 : Tendsto (fun x : E => ‖φ‖ * q (x - x0)) (𝓝 x0) (𝓝 0) := by
            have : Continuous (fun x : E => ‖φ‖ * q (x - x0)) :=
              continuous_const.mul (hq.comp (continuous_id.sub continuous_const))
            have h := this.tendsto x0
            simpa using h
          have : Tendsto (fun x : E => φ (show Q E q from x)) (𝓝 x0) (𝓝 (φ (show Q E q from x0))) := by
            rw [tendsto_iff_dist_tendsto_zero]
            exact squeeze_zero (fun _ => dist_nonneg) (fun x => by rw [Real.dist_eq]; exact hb x) h0
          exact this }
    obtain ⟨C, hC⟩ := hN ell
    exact ⟨C, fun i => hC i.1 i.2⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  refine ⟨C', fun x hx => ?_⟩
  obtain ⟨φ, hφ1, hφx⟩ := exists_dual_vector'' ℝ (show Q E q from x)
  have h1 : g ⟨x, hx⟩ φ = ‖(show Q E q from x)‖ := hφx
  have h2 : ‖g ⟨x, hx⟩ φ‖ ≤ ‖g ⟨x, hx⟩‖ * ‖φ‖ := (g ⟨x, hx⟩).le_opNorm φ
  have h3 := hC' ⟨x, hx⟩
  have h4 : 0 ≤ ‖g ⟨x, hx⟩‖ := ContinuousLinearMap.opNorm_nonneg _
  rw [h1, norm_norm] at h2
  have : q x = ‖(show Q E q from x)‖ := rfl
  rw [this]
  calc ‖(show Q E q from x)‖ ≤ ‖g ⟨x, hx⟩‖ * ‖φ‖ := h2
    _ ≤ ‖g ⟨x, hx⟩‖ * 1 := by gcongr
    _ ≤ C' := by simpa using h3



theorem normable_of_weakly_bounded {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (N : Set E) (hN0 : N ∈ 𝓝 (0 : E))
    (hN : ∀ ell : E →L[ℝ] ℝ, ∃ C, ∀ x ∈ N, |ell x| ≤ C) :
    ∃ p : Seminorm ℝ E, (∀ x : E, p x = 0 → x = 0) ∧
      ∀ U : Set E, U ∈ 𝓝 (0 : E) ↔ ∃ epsilon : ℝ, 0 < epsilon ∧ {x : E | p x < epsilon} ⊆ U := by
  obtain ⟨N', ⟨hN'0, hN'b, hN'c⟩, hN'N⟩ := (nhds_hasBasis_absConvex ℝ E).mem_iff.mp hN0
  simp only [id] at hN'N
  let gs : ∀ s : Set E, s ∈ 𝓝 (0 : E) → Balanced ℝ s → Convex ℝ s → Seminorm ℝ E :=
    fun s hs hb hc => gaugeSeminorm hb hc (absorbent_nhds_zero hs)
  have gs_apply : ∀ (s : Set E) (hs : s ∈ 𝓝 (0 : E)) (hb : Balanced ℝ s) (hc : Convex ℝ s) (x : E),
      gs s hs hb hc x = gauge s x := fun _ _ _ _ _ => rfl
  have gs_cont : ∀ (s : Set E) (hs : s ∈ 𝓝 (0 : E)) (hb : Balanced ℝ s) (hc : Convex ℝ s),
      Continuous (gs s hs hb hc) := fun s hs hb hc => continuous_gauge hc hs
  have gs_sub : ∀ (s : Set E) (hs : s ∈ 𝓝 (0 : E)) (hb : Balanced ℝ s) (hc : Convex ℝ s),
      {x : E | gs s hs hb hc x < 1} ⊆ s := fun s hs hb hc x hx =>
    setOfPred_gauge_lt_one_subset_self hc (mem_of_mem_nhds hs) (absorbent_nhds_zero hs) hx
  set p := gs N' hN'0 hN'b hN'c with hp
  -- key: every continuous seminorm of the form gs is dominated by a multiple of p
  have key : ∀ V : Set E, V ∈ 𝓝 (0 : E) → ∃ ε : ℝ, 0 < ε ∧ {x : E | p x < ε} ⊆ V := by
    intro V hV
    obtain ⟨V', ⟨hV'0, hV'b, hV'c⟩, hV'V⟩ := (nhds_hasBasis_absConvex ℝ E).mem_iff.mp hV
    simp only [id] at hV'V
    set q := gs V' hV'0 hV'b hV'c with hq
    obtain ⟨C, hC⟩ := mackey_seminorm q (gs_cont V' hV'0 hV'b hV'c) N'
      (fun ell => by
        obtain ⟨C, hC⟩ := hN ell
        exact ⟨C, fun x hx => hC x (hN'N hx)⟩)
    have hC0 : 0 ≤ C := by
      have := hC 0 (mem_of_mem_nhds hN'0)
      simpa using this
    refine ⟨1 / (C + 1), by positivity, fun x hx => ?_⟩
    have hx' : p x < 1 / (C + 1) := hx
    obtain ⟨t, hpt, htl⟩ := exists_between hx'
    have hqx : q x ≤ C * t := by
      have hpx : gauge N' x < t := hpt
      obtain ⟨b, hb0, hbt, hxb⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero hN'0) hpx
      obtain ⟨y, hy, rfl⟩ := hxb
      have : q (b • y) = b * q y := by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hb0]
      rw [this]
      have := hC y hy
      calc b * q y ≤ b * C := by gcongr
        _ ≤ t * C := by gcongr
        _ = C * t := by ring
    have : q x < 1 := by
      calc q x ≤ C * t := hqx
        _ ≤ C * (1 / (C + 1)) := by gcongr
        _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith
    exact hV'V (gs_sub V' hV'0 hV'b hV'c this)
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    have hx0 : ∀ V ∈ 𝓝 (0 : E), x ∈ V := by
      intro V hV
      obtain ⟨ε, hε, hεV⟩ := key V hV
      exact hεV (by simp [hx, hε])
    by_contra hne
    have : ({x}ᶜ : Set E) ∈ 𝓝 (0 : E) :=
      isOpen_compl_singleton.mem_nhds (by simpa using Ne.symm hne)
    exact hx0 _ this rfl
  · intro U
    constructor
    · exact key U
    · rintro ⟨ε, hε, hεU⟩
      refine Filter.mem_of_superset ?_ hεU
      have hcont : Continuous p := gs_cont N' hN'0 hN'b hN'c
      have : IsOpen {x : E | p x < ε} := isOpen_lt hcont continuous_const
      exact this.mem_nhds (by simp [hε])



theorem not_cont_part {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    (hNonNormable : ¬ IsNormableLC E)
    (alpha : E →L[ℝ] ℝ) (hAlpha : alpha ≠ 0) :
    ∀ tau : TopologicalSpace (E →L[ℝ] ℝ),
      letI : TopologicalSpace (E →L[ℝ] ℝ) := tau
      IsTopologicalAddGroup (E →L[ℝ] ℝ) → ContinuousSMul ℝ (E →L[ℝ] ℝ) →
        T2Space (E →L[ℝ] ℝ) →
        ¬ Continuous (fun p : {x : E | -(1 / 2 : ℝ) < alpha x} × (E →L[ℝ] ℝ) =>
          cotangentExamplePullback alpha p.1.val p.2) := by
  intro tau
  letI : TopologicalSpace (E →L[ℝ] ℝ) := tau
  intro h1 h2 h3 hc
  haveI := h1
  haveI := h2
  haveI := h3
  set U : Set E := {x : E | -(1 / 2 : ℝ) < alpha x} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const alpha.continuous
  have h0U : (0 : E) ∈ U := by simp [hUdef]
  let z : U := ⟨0, h0U⟩
  -- the map G
  let G : U × (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) := fun p => (p.2 p.1.val) • alpha
  have hG : Continuous G := by
    have hP : Continuous (fun p : U × (E →L[ℝ] ℝ) => cotangentExamplePullback alpha p.1.val p.2) := hc
    have hQ : Continuous (fun p : U × (E →L[ℝ] ℝ) => (1 + alpha p.1.val) • p.2) := by
      have hs : Continuous (fun p : U × (E →L[ℝ] ℝ) => (1 + alpha p.1.val : ℝ)) :=
        continuous_const.add (alpha.continuous.comp (continuous_subtype_val.comp continuous_fst))
      exact hs.smul (continuous_snd : Continuous (fun p : U × (E →L[ℝ] ℝ) => p.2))
    have := hP.sub hQ
    refine this.congr (fun p => ?_)
    simp [cotangentExamplePullback, G]
  have hG0 : G (z, 0) = 0 := by simp [G, z]
  -- balanced neighborhood avoiding alpha
  have hnb : ({alpha}ᶜ : Set (E →L[ℝ] ℝ)) ∈ 𝓝 (0 : E →L[ℝ] ℝ) :=
    isOpen_compl_singleton.mem_nhds (by simpa using Ne.symm hAlpha)
  obtain ⟨W', ⟨hW'0, hW'b⟩, hW'sub⟩ := (nhds_basis_balanced ℝ (E →L[ℝ] ℝ)).mem_iff.mp hnb
  simp only [id] at hW'sub
  have hpre : G ⁻¹' W' ∈ 𝓝 ((z, (0 : E →L[ℝ] ℝ))) := by
    apply hG.continuousAt.preimage_mem_nhds
    rw [hG0]; exact hW'0
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hpre
  have hN0 : Subtype.val '' u ∈ 𝓝 (0 : E) := by
    have : Topology.IsOpenEmbedding (Subtype.val : U → E) := hUo.isOpenEmbedding_subtypeVal
    have h := this.map_nhds_eq z
    have : (Subtype.val '' u) ∈ Filter.map (Subtype.val : U → E) (𝓝 z) := Filter.image_mem_map hu
    rw [h] at this
    exact this
  have hbd : ∀ ell : E →L[ℝ] ℝ, ∃ C, ∀ x ∈ Subtype.val '' u, |ell x| ≤ C := by
    intro ell
    have hcs : Continuous (fun c : ℝ => c • ell) := continuous_id.smul continuous_const
    have hv' : (fun c : ℝ => c • ell) ⁻¹' v ∈ 𝓝 (0 : ℝ) := by
      apply hcs.continuousAt.preimage_mem_nhds
      simpa using hv
    obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.mp hv'
    have hc2 : (ε / 2) • ell ∈ v := hεv (by simp [abs_of_pos hε, hε, half_lt_self])
    refine ⟨2 / ε, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have hmem : (y, (ε / 2) • ell) ∈ u ×ˢ v := ⟨hy, hc2⟩
    have hGm : G (y, (ε / 2) • ell) ∈ W' := huv hmem
    simp only [G, ContinuousLinearMap.smul_apply, smul_eq_mul] at hGm
    by_contra hlt
    push Not at hlt
    set t : ℝ := ε / 2 * ell y.val with ht
    have hge : 1 ≤ |t| := by
      rw [ht, abs_mul, abs_of_pos (by positivity : 0 < ε / 2)]
      have : 2 / ε * (ε / 2) = 1 := by field_simp
      nlinarith [abs_nonneg (ell y.val), hε]
    have hbal := hW'b (t⁻¹) (by rw [norm_inv, Real.norm_eq_abs]; exact inv_le_one_of_one_le₀ hge)
    have hα : alpha ∈ W' := by
      have : t⁻¹ • (t • alpha) = alpha := by
        have ht0 : t ≠ 0 := by
          intro h; rw [h] at hge; simp at hge; linarith
        rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
      rw [← this]
      exact hbal ⟨_, hGm, rfl⟩
    exact hW'sub hα rfl
  obtain ⟨p, hp0, hpn⟩ := normable_of_weakly_bounded _ hN0 hbd
  exact hNonNormable ⟨p, hp0, hpn⟩

end E275

namespace E275

section Tower
variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

def dTower (alpha : E →L[ℝ] ℝ) (ψ : ℕ → ℝ → ℝ) (n : ℕ) (y : E) (a : Fin n → E) : E :=
  (ψ n (alpha y) * ∏ i, alpha (a i)) • y +
    ∑ i, (ψ (n - 1) (alpha y) * ∏ j, (if j = i then (1 : ℝ) else alpha (a j))) • a i

lemma hasDerivAt_psi (f : ℝ → ℝ) (d s c : ℝ) (hs : HasDerivAt f d s) :
    HasDerivAt (fun t : ℝ => f (s + t * c)) (d * c) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => s + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add s
  have h2 : HasDerivAt f d ((fun t : ℝ => s + t * c) 0) := by simpa using hs
  exact h2.comp (0:ℝ) h1

lemma prod_castSucc_ite {n : ℕ} (F : Fin (n+1) → ℝ) (i : Fin n) :
    ∏ j : Fin (n+1), (if j = i.castSucc then (1:ℝ) else F j) =
      (∏ k : Fin n, (if k = i then (1:ℝ) else F k.castSucc)) * F (Fin.last n) := by
  rw [Fin.prod_univ_castSucc]
  have : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
  simp [Fin.castSucc_inj, this]

lemma prod_last_ite {n : ℕ} (F : Fin (n+1) → ℝ) :
    ∏ j : Fin (n+1), (if j = Fin.last n then (1:ℝ) else F j) = ∏ k : Fin n, F k.castSucc := by
  rw [Fin.prod_univ_castSucc]
  simp [Fin.castSucc_ne_last]

lemma tendsto_slope_smul {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (g t • v - g 0 • v)) (𝓝[≠] (0:ℝ)) (𝓝 (g' • v)) := by
  have := (hasDerivAt_iff_tendsto_slope_zero.mp hg).smul_const v
  refine this.congr (fun t => ?_)
  simp [← sub_smul, smul_smul]

lemma dTower_slope (alpha : E →L[ℝ] ℝ) (I : Set ℝ) (ψ : ℕ → ℝ → ℝ)
    (hψd : ∀ n, ∀ s ∈ I, HasDerivAt (ψ n) (ψ (n+1) s) s)
    (n : ℕ) (x : E) (hx : alpha x ∈ I) (a : Fin n → E) (h : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (dTower alpha ψ n (x + t • h) a - dTower alpha ψ n x a))
      (𝓝[≠] (0:ℝ)) (𝓝 (dTower alpha ψ (n+1) x (Fin.snoc a h))) := by
  set P : ℝ := ∏ i, alpha (a i) with hP
  set Q : Fin n → ℝ := fun i => ∏ j, (if j = i then (1 : ℝ) else alpha (a j)) with hQ
  have hα : ∀ t : ℝ, alpha (x + t • h) = alpha x + t * alpha h := by
    intro t; simp
  have hG : HasDerivAt (fun t : ℝ => ψ n (alpha x + t * alpha h) * P)
      (ψ (n+1) (alpha x) * alpha h * P) 0 :=
    (hasDerivAt_psi (ψ n) _ _ (alpha h) (hψd n _ hx)).mul_const P
  have hGh : HasDerivAt (fun t : ℝ => t * (ψ n (alpha x + t * alpha h) * P))
      (ψ n (alpha x) * P) 0 := by
    have := (hasDerivAt_id' (0:ℝ)).mul hG
    exact this.congr_deriv (by simp)
  have hGi : ∀ i : Fin n, HasDerivAt (fun t : ℝ => ψ (n-1) (alpha x + t * alpha h) * Q i)
      (ψ (n-1+1) (alpha x) * alpha h * Q i) 0 := fun i =>
    (hasDerivAt_psi (ψ (n-1)) _ _ (alpha h) (hψd (n-1) _ hx)).mul_const (Q i)
  have T1 := tendsto_slope_smul hG x
  have T2 := tendsto_slope_smul hGh h
  have T3 : Tendsto (fun t : ℝ => t⁻¹ • (∑ i, (ψ (n-1) (alpha x + t * alpha h) * Q i) • a i
        - ∑ i, (ψ (n-1) (alpha x + 0 * alpha h) * Q i) • a i)) (𝓝[≠] (0:ℝ))
      (𝓝 (∑ i, (ψ (n-1+1) (alpha x) * alpha h * Q i) • a i)) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => tendsto_slope_smul (hGi i) (a i))
    refine this.congr (fun t => ?_)
    simp [← Finset.sum_sub_distrib, Finset.smul_sum]
  have T := (T1.add T2).add T3
  have hpoint : ∀ t : ℝ, dTower alpha ψ n (x + t • h) a =
      (ψ n (alpha x + t * alpha h) * P) • x + (t * (ψ n (alpha x + t * alpha h) * P)) • h +
        ∑ i, (ψ (n-1) (alpha x + t * alpha h) * Q i) • a i := by
    intro t
    simp only [dTower, hα, smul_add, smul_smul, hP, hQ]
    rw [mul_comm (ψ n (alpha x + t * alpha h) * ∏ i, alpha (a i)) t]
  have e0 : dTower alpha ψ n x a = (ψ n (alpha x + 0 * alpha h) * P) • x +
      (0 * (ψ n (alpha x + 0 * alpha h) * P)) • h +
        ∑ i, (ψ (n-1) (alpha x + 0 * alpha h) * Q i) • a i := by
    have := hpoint 0
    simpa using this
  have hlim : (ψ (n+1) (alpha x) * alpha h * P) • x + (ψ n (alpha x) * P) • h +
      ∑ i, (ψ (n-1+1) (alpha x) * alpha h * Q i) • a i =
        dTower alpha ψ (n+1) x (Fin.snoc a h) := by
    have hsum : ∀ i : Fin n, (ψ (n-1+1) (alpha x) * alpha h * Q i) • a i =
        (ψ n (alpha x) * (alpha h * Q i)) • a i := by
      intro i
      have : n - 1 + 1 = n := Nat.sub_add_cancel i.pos
      rw [this, mul_assoc]
    simp only [dTower, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Nat.add_sub_cancel, hsum]
    have hl : ∀ i : Fin n, ¬ (Fin.last n = i.castSucc) := fun i => (Fin.castSucc_lt_last i).ne'
    simp only [Fin.castSucc_inj, hl, Fin.castSucc_ne_last, if_false, if_true, mul_one, hP, hQ]
    have h1 : (ψ (n + 1) (alpha x) * alpha h * ∏ i, alpha (a i)) =
        ψ (n + 1) (alpha x) * ((∏ i, alpha (a i)) * alpha h) := by ring
    have h2 : ∀ x_1 : Fin n, (ψ n (alpha x) * (alpha h * ∏ j, if j = x_1 then (1:ℝ) else alpha (a j))) =
        ψ n (alpha x) * ((∏ x, if x = x_1 then (1:ℝ) else alpha (a x)) * alpha h) := by
      intro i; ring
    simp only [h1, h2]
    abel
  rw [← hlim]
  refine T.congr (fun t => ?_)
  rw [hpoint t, e0]
  simp only [smul_sub, smul_add]
  abel


theorem smooth_of_tower (alpha : E →L[ℝ] ℝ) (I : Set ℝ) (ψ : ℕ → ℝ → ℝ)
    (hψc : ∀ n, ContinuousOn (ψ n) I)
    (hψd : ∀ n, ∀ s ∈ I, HasDerivAt (ψ n) (ψ (n+1) s) s) :
    IsMBSmoothOn {y : E | alpha y ∈ I} (fun y => ψ 0 (alpha y) • y) := by
  refine ⟨dTower alpha ψ, ?_, ?_, ?_⟩
  · intro x hx
    simp [dTower]
  · intro n
    have hψn : ContinuousOn (fun p : E × (Fin n → E) => ψ n (alpha p.1))
        ({y : E | alpha y ∈ I} ×ˢ (Set.univ : Set (Fin n → E))) := by
      refine (hψc n).comp (alpha.continuous.comp continuous_fst).continuousOn ?_
      intro p hp
      exact hp.1
    have hψm : ContinuousOn (fun p : E × (Fin n → E) => ψ (n-1) (alpha p.1))
        ({y : E | alpha y ∈ I} ×ˢ (Set.univ : Set (Fin n → E))) := by
      refine (hψc (n-1)).comp (alpha.continuous.comp continuous_fst).continuousOn ?_
      intro p hp
      exact hp.1
    have hP : Continuous (fun p : E × (Fin n → E) => ∏ i, alpha (p.2 i)) :=
      continuous_finset_prod _ (fun i _ => alpha.continuous.comp ((continuous_apply i).comp continuous_snd))
    have hQ : ∀ i : Fin n, Continuous (fun p : E × (Fin n → E) =>
        ∏ j, (if j = i then (1 : ℝ) else alpha (p.2 j))) := by
      intro i
      refine continuous_finset_prod _ (fun j _ => ?_)
      by_cases hj : j = i
      · simp [hj]; exact continuous_const
      · simp [hj]; exact alpha.continuous.comp ((continuous_apply j).comp continuous_snd)
    unfold dTower
    refine ContinuousOn.add ?_ ?_
    · exact (hψn.mul hP.continuousOn).smul continuous_fst.continuousOn
    · refine continuousOn_finset_sum _ (fun i _ => ?_)
      exact (hψm.mul (hQ i).continuousOn).smul
        ((continuous_apply i).comp continuous_snd).continuousOn
  · intro n x hx a h
    exact dTower_slope alpha I ψ hψd n x hx a h

end Tower
end E275

namespace E275

theorem tower_of_contDiffOn (φ : ℝ → ℝ) (I : Set ℝ) (hI : IsOpen I) (h : ContDiffOn ℝ ∞ φ I) :
    (∀ n, ContinuousOn (iteratedDeriv n φ) I) ∧
    ∀ n, ∀ s ∈ I, HasDerivAt (iteratedDeriv n φ) (iteratedDeriv (n+1) φ s) s := by
  have hu : UniqueDiffOn ℝ I := hI.uniqueDiffOn
  constructor
  · intro n
    have := h.continuousOn_iteratedDerivWithin (m := n) (by exact_mod_cast le_top) hu
    exact this.congr (iteratedDerivWithin_of_isOpen hI).symm
  · intro n s hs
    have h1 := h.differentiableOn_iteratedDerivWithin (m := n) (by exact_mod_cast WithTop.coe_lt_top _) hu
    have h2 : DifferentiableOn ℝ (iteratedDeriv n φ) I :=
      h1.congr (iteratedDerivWithin_of_isOpen hI).symm
    have h3 : DifferentiableAt ℝ (iteratedDeriv n φ) s := h2.differentiableAt (hI.mem_nhds hs)
    have := h3.hasDerivAt
    rwa [← iteratedDeriv_succ] at this

end E275

namespace E275

section D
variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma hasDir_example (alpha : E →L[ℝ] ℝ) (x v : E) :
    HasDirectionalDerivative (cotangentExample alpha) x v ((1 + alpha x) • v + alpha v • x) := by
  unfold HasDirectionalDerivative
  have hlim : Tendsto (fun t : ℝ => ((1 + alpha x) • v + alpha v • x) + t • (alpha v • v))
      (𝓝[≠] (0:ℝ)) (𝓝 ((1 + alpha x) • v + alpha v • x)) := by
    have : Continuous (fun t : ℝ => ((1 + alpha x) • v + alpha v • x) + t • (alpha v • v)) := by
      fun_prop
    have h := this.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [cotangentExample, map_add, map_smul, smul_eq_mul]
  have : ((1 + (alpha x + t * alpha v)) • (x + t • v) - (1 + alpha x) • x) =
      t • (((1 + alpha x) • v + alpha v • x) + t • (alpha v • v)) := by
    module
  rw [this, inv_smul_smul₀ ht0]

lemma dd_unique [T2Space E] {f : E → E} {x h y : E} (hf : HasDirectionalDerivative f x h y) :
    directionalDerivative f x h = y := by
  have hex : ∃ y, HasDirectionalDerivative f x h y := ⟨y, hf⟩
  have h1 : HasDirectionalDerivative f x h (directionalDerivative f x h) :=
    Classical.epsilon_spec hex
  exact tendsto_nhds_unique h1 hf

lemma dd_example [T2Space E] (alpha : E →L[ℝ] ℝ) (x v : E) :
    directionalDerivative (cotangentExample alpha) x v = (1 + alpha x) • v + alpha v • x :=
  dd_unique (hasDir_example alpha x v)


lemma exists_equiv_example [T2Space E] (alpha : E →L[ℝ] ℝ) (x : E) (h1 : alpha x ≠ -1)
    (h2 : alpha x ≠ -(1 / 2 : ℝ)) :
    ∃ A : E ≃L[ℝ] E, ∀ v : E,
      A v = directionalDerivative (cotangentExample alpha) x v := by
  set a := alpha x with ha
  have hne1 : 1 + a ≠ 0 := fun h => h1 (by linarith)
  have hne2 : 1 + 2 * a ≠ 0 := fun h => h2 (by linarith)
  let f₁ : E →L[ℝ] E := (1 + a) • ContinuousLinearMap.id ℝ E + alpha.smulRight x
  let f₂ : E →L[ℝ] E := (1 + a)⁻¹ • (ContinuousLinearMap.id ℝ E - (1 + 2 * a)⁻¹ • alpha.smulRight x)
  have hf1 : ∀ v, f₁ v = (1 + a) • v + alpha v • x := by
    intro v; simp [f₁]
  have hf2 : ∀ w, f₂ w = (1 + a)⁻¹ • (w - ((1 + 2 * a)⁻¹ * alpha w) • x) := by
    intro w; simp [f₂, smul_smul]
  have hl : Function.LeftInverse f₂ f₁ := by
    intro v
    rw [hf1, hf2]
    have hw : alpha ((1 + a) • v + alpha v • x) = (1 + 2 * a) * alpha v := by
      simp [← ha]; ring
    rw [hw]
    have : (1 + 2 * a)⁻¹ * ((1 + 2 * a) * alpha v) = alpha v := by field_simp
    rw [this]
    have : (1 + a) • v + alpha v • x - alpha v • x = (1 + a) • v := by abel
    rw [this, inv_smul_smul₀ hne1]
  have hr : Function.RightInverse f₂ f₁ := by
    intro w
    rw [hf1, hf2]
    set c := (1 + 2 * a)⁻¹ * alpha w with hc
    have hα : alpha ((1 + a)⁻¹ • (w - c • x)) = c := by
      simp only [map_smul, map_sub, smul_eq_mul, ← ha]
      rw [hc]
      have hne2' : 1 + a * 2 ≠ 0 := by rw [mul_comm]; exact hne2
      field_simp
      ring
    rw [hα, smul_smul, mul_inv_cancel₀ hne1, one_smul]
    abel
  refine ⟨ContinuousLinearEquiv.equivOfInverse f₁ f₂ hl hr, fun v => ?_⟩
  rw [dd_example]
  simp [ContinuousLinearEquiv.equivOfInverse, hf1, ha]


lemma qsi_comp (a : ℝ) (h : -(1/2 : ℝ) < a) : quadraticScalarInverse ((1 + a) * a) = a := by
  unfold quadraticScalarInverse
  have : 1 + 4 * ((1 + a) * a) = (1 + 2 * a) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]
  ring

lemma qsi_prop (s : ℝ) (h : -(1/4 : ℝ) < s) :
    -(1/2 : ℝ) < quadraticScalarInverse s ∧
      (1 + quadraticScalarInverse s) * quadraticScalarInverse s = s := by
  have hr : 0 < Real.sqrt (1 + 4 * s) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + 4 * s) ^ 2 = 1 + 4 * s := Real.sq_sqrt (by linarith)
  unfold quadraticScalarInverse
  constructor
  · linarith
  · nlinarith

lemma sets_part (alpha : E →L[ℝ] ℝ) :
    let U : Set E := {x | -(1 / 2 : ℝ) < alpha x}
    let V : Set E := {y | -(1 / 4 : ℝ) < alpha y}
    (IsOpen U ∧ (0 : E) ∈ U ∧ IsOpen V ∧ (0 : E) ∈ V ∧
      Set.MapsTo (cotangentExample alpha) U V ∧
      Set.MapsTo (cotangentExampleInverse alpha) V U ∧
      (∀ x ∈ U, cotangentExampleInverse alpha (cotangentExample alpha x) = x) ∧
      (∀ y ∈ V, cotangentExample alpha (cotangentExampleInverse alpha y) = y)) := by
  intro U V
  refine ⟨isOpen_lt continuous_const alpha.continuous, by simp [U], isOpen_lt continuous_const alpha.continuous,
    by simp [V], ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : -(1/2 : ℝ) < alpha x := hx
    show -(1 / 4 : ℝ) < alpha (cotangentExample alpha x)
    simp only [cotangentExample, map_smul, smul_eq_mul]
    have hp : 0 < alpha x + 1/2 := by linarith
    have : 0 < (alpha x + 1/2) ^ 2 := by positivity
    nlinarith
  · intro y hy
    have hy' : -(1/4 : ℝ) < alpha y := hy
    obtain ⟨h1, h2⟩ := qsi_prop _ hy'
    show -(1 / 2 : ℝ) < alpha (cotangentExampleInverse alpha y)
    simp only [cotangentExampleInverse, map_smul, smul_eq_mul]
    have hpos : 0 < 1 + quadraticScalarInverse (alpha y) := by linarith
    have : (1 + quadraticScalarInverse (alpha y))⁻¹ * alpha y = quadraticScalarInverse (alpha y) := by
      rw [inv_mul_eq_iff_eq_mul₀ hpos.ne']; linarith [h2]
    rw [this]; exact h1
  · intro x hx
    have hx' : -(1/2 : ℝ) < alpha x := hx
    simp only [cotangentExampleInverse, cotangentExample, map_smul, smul_eq_mul]
    have hq : quadraticScalarInverse ((1 + alpha x) * alpha x) = alpha x := qsi_comp _ hx'
    have hne : 1 + alpha x ≠ 0 := by intro h; linarith
    rw [hq, inv_smul_smul₀ hne]
  · intro y hy
    have hy' : -(1/4 : ℝ) < alpha y := hy
    obtain ⟨h1, h2⟩ := qsi_prop _ hy'
    have hpos : 0 < 1 + quadraticScalarInverse (alpha y) := by linarith
    have : alpha (cotangentExampleInverse alpha y) = quadraticScalarInverse (alpha y) := by
      simp only [cotangentExampleInverse, map_smul, smul_eq_mul]
      rw [inv_mul_eq_iff_eq_mul₀ hpos.ne']; linarith [h2]
    simp only [cotangentExample, this]
    simp only [cotangentExampleInverse]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]


def psiEx : ℕ → ℝ → ℝ
  | 0 => fun s => 1 + s
  | 1 => fun _ => 1
  | _ + 2 => fun _ => 0

lemma smooth_example (alpha : E →L[ℝ] ℝ) : IsMBSmoothOn Set.univ (cotangentExample alpha) := by
  have h := smooth_of_tower alpha Set.univ psiEx
    (by
      intro n
      rcases n with _ | _ | n
      · exact (continuous_const.add continuous_id).continuousOn
      · exact continuousOn_const
      · exact continuousOn_const)
    (by
      intro n s _
      rcases n with _ | _ | n
      · simpa [psiEx] using (hasDerivAt_id s).const_add 1
      · simpa [psiEx] using hasDerivAt_const s (1 : ℝ)
      · simpa [psiEx] using hasDerivAt_const s (0 : ℝ))
  have e : {y : E | alpha y ∈ (Set.univ : Set ℝ)} = Set.univ := by ext; simp
  rw [e] at h
  convert h using 1
  funext y
  simp [cotangentExample, psiEx]

lemma contDiffOn_phi :
    ContDiffOn ℝ ∞ (fun s : ℝ => (1 + quadraticScalarInverse s)⁻¹) (Set.Ioi (-(1/4 : ℝ))) := by
  intro s hs
  have hs' : -(1/4 : ℝ) < s := hs
  have hpos : 0 < 1 + 4 * s := by linarith
  have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => 1 + 4 * s) s := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => Real.sqrt (1 + 4 * s)) s := h1.sqrt hpos.ne'
  have h3 : ContDiffAt ℝ ∞ (fun s : ℝ => 1 + quadraticScalarInverse s) s := by
    unfold quadraticScalarInverse
    exact contDiffAt_const.add ((h2.sub contDiffAt_const).div_const 2)
  have hne : 1 + quadraticScalarInverse s ≠ 0 := by
    have := (qsi_prop s hs').1; linarith
  exact (h3.inv hne).contDiffWithinAt

lemma smooth_inverse (alpha : E →L[ℝ] ℝ) :
    IsMBSmoothOn {y : E | -(1 / 4 : ℝ) < alpha y} (cotangentExampleInverse alpha) := by
  obtain ⟨hc, hd⟩ := tower_of_contDiffOn _ _ isOpen_Ioi contDiffOn_phi
  have h := smooth_of_tower alpha (Set.Ioi (-(1/4 : ℝ)))
    (fun n => iteratedDeriv n (fun s : ℝ => (1 + quadraticScalarInverse s)⁻¹)) hc hd
  convert h using 1
  · ext y; simp
  · funext y; simp [cotangentExampleInverse]

end D
end E275

theorem solution
    {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    (hNonNormable : ¬ IsNormableLC E)
    (alpha : E →L[ℝ] ℝ) (hAlpha : alpha ≠ 0) :
    let U : Set E := {x | -(1 / 2 : ℝ) < alpha x}
    let V : Set E := {y | -(1 / 4 : ℝ) < alpha y}
    IsMBSmoothOn Set.univ (cotangentExample alpha) ∧
    (∀ x v : E, directionalDerivative (cotangentExample alpha) x v =
      (1 + alpha x) • v + alpha v • x) ∧
    (∀ x : E, alpha x ≠ -1 → alpha x ≠ -(1 / 2 : ℝ) →
      ∃ A : E ≃L[ℝ] E, ∀ v : E,
        A v = directionalDerivative (cotangentExample alpha) x v) ∧
    (IsOpen U ∧ (0 : E) ∈ U ∧ IsOpen V ∧ (0 : E) ∈ V ∧
      Set.MapsTo (cotangentExample alpha) U V ∧
      Set.MapsTo (cotangentExampleInverse alpha) V U ∧
      (∀ x ∈ U, cotangentExampleInverse alpha (cotangentExample alpha x) = x) ∧
      (∀ y ∈ V, cotangentExample alpha (cotangentExampleInverse alpha y) = y) ∧
      IsMBSmoothOn V (cotangentExampleInverse alpha)) ∧
    (∀ (x : E) (ell : E →L[ℝ] ℝ) (v : E),
      cotangentExamplePullback alpha x ell v =
        ell (directionalDerivative (cotangentExample alpha) x v)) ∧
    (∀ tau : TopologicalSpace (E →L[ℝ] ℝ),
      letI : TopologicalSpace (E →L[ℝ] ℝ) := tau
      IsTopologicalAddGroup (E →L[ℝ] ℝ) → ContinuousSMul ℝ (E →L[ℝ] ℝ) →
        T2Space (E →L[ℝ] ℝ) →
        ¬ Continuous (fun p : U × (E →L[ℝ] ℝ) =>
          cotangentExamplePullback alpha p.1.val p.2)) := by
  intro U V
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := E275.sets_part alpha
  refine ⟨E275.smooth_example alpha, E275.dd_example alpha, fun x h1 h2 => E275.exists_equiv_example alpha x h1 h2,
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, E275.smooth_inverse alpha⟩, ?_, E275.not_cont_part hNonNormable alpha hAlpha⟩
  intro x ell v
  rw [E275.dd_example]
  simp [cotangentExamplePullback, mul_comm]
