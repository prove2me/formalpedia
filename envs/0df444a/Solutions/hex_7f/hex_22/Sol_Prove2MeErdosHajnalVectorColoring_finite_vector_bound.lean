-- Prove2me | solution 1 for Prove2MeErdosHajnalVectorColoring.finite_vector_bound
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:15:36.364486+00:00
-- url     : https://prove2.me/submissions/b656fa4f-549e-4fa3-b6d9-53e6a88ccd6f

import Definitions.hex_a3.hex_07.Def_Prove2MeErdosHajnalVectorColoring

open Prove2MeErdosHajnalVectorColoring Filter Topology TopologicalSpace
open scoped BigOperators InnerProductSpace

namespace VectorBound

variable {V ι : Type*}

-- Only the coordinates in the chosen finite approximations need labels.
private theorem labels (e : V ↪ ℝ) (s : V → Finset ι) :
    ∃ p : ι → ℝ × ℕ, ∀ v, Set.InjOn p (s v : Set ι) := by
  classical
  have hm (v : V) : ∃ m : ι → ℕ, Set.InjOn m (s v : Set ι) := by
    obtain ⟨f, hf⟩ := exists_injective_nat ↥(s v)
    refine ⟨fun i => if h : i ∈ s v then f ⟨i, h⟩ else 0, ?_⟩
    intro i hi j hj h
    simp only [dif_pos (show i ∈ s v from hi), dif_pos (show j ∈ s v from hj)] at h
    exact congrArg Subtype.val (hf h)
  choose m hm using hm
  refine ⟨fun i => if h : ∃ v, i ∈ s v then (e h.choose, m h.choose i) else 0, ?_⟩
  intro v i hi j hj h
  have hi' : ∃ v, i ∈ s v := ⟨v, hi⟩
  have hj' : ∃ v, j ∈ s v := ⟨v, hj⟩
  simp only [dif_pos hi', dif_pos hj', Prod.mk.injEq] at h
  have he := e.injective h.1
  have hcode := h.2
  rw [he] at hcode
  exact hm hj'.choose (he ▸ hi'.choose_spec) hj'.choose_spec hcode

-- A finite union of basic open sets records the signs on a finite set of labels.
private theorem signColors (e : V ↪ ℝ) (s : V → Finset ι) (a : V → ι → ℝ) :
    ∃ c : V → ℕ, ∀ u v, c u = c v → ∀ i ∈ s u, i ∈ s v → 0 ≤ a u i * a v i := by
  classical
  obtain ⟨p, hp⟩ := labels e s
  let B := countableBasis (ℝ × ℕ)
  have hc (v : V) : ∃ C : Finset B, ∀ i ∈ s v,
      0 ≤ a v i ↔ ∃ b ∈ C, p i ∈ b.val := by
    let P := (s v).filter fun i => 0 ≤ a v i
    let N := (s v).filter fun i => ¬ 0 ≤ a v i
    let U := (p '' (N : Set ι))ᶜ
    have ho : IsOpen U := (N.finite_toSet.image p).isClosed.isOpen_compl
    have hsep (i : P) : ∃ b : B, p i ∈ b.val ∧ b.val ⊆ U := by
      obtain ⟨hi, hpos⟩ := Finset.mem_filter.mp i.property
      have hmem : p i ∈ U := by
        rintro ⟨j, hj, heq⟩
        obtain ⟨hj', hn⟩ := Finset.mem_filter.mp (show j ∈ N from hj)
        exact hn ((hp v hj' hi heq).symm ▸ hpos)
      obtain ⟨b, hb, hbi, hsub⟩ :=
        (isBasis_countableBasis (ℝ × ℕ)).exists_subset_of_mem_open hmem ho
      exact ⟨⟨b, hb⟩, hbi, hsub⟩
    choose b hb using hsep
    refine ⟨P.attach.image b, fun i hi => ⟨fun h => ?_, ?_⟩⟩
    · let j : P := ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
      exact ⟨b j, Finset.mem_image_of_mem b (Finset.mem_attach _ j), (hb j).1⟩
    · rintro ⟨w, hw, hiw⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      by_contra hn
      exact (hb j).2 hiw ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, rfl⟩
  choose C hC using hc
  obtain ⟨f, hf⟩ := exists_injective_nat (Finset B)
  refine ⟨fun v => f (C v), fun u v h i hi hj => ?_⟩
  have heq : 0 ≤ a u i ↔ 0 ≤ a v i := by rw [hC u i hi, hC v i hj, hf h]
  by_cases hu : 0 ≤ a u i
  · exact mul_nonneg hu (heq.mp hu)
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hu) (le_of_not_ge (mt heq.mpr hu))

private theorem hilbertColor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : V ↪ ℝ) (x : V → H) (hx : ∀ v, ‖x v‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : V → ℕ, ∀ u v, c u = c v → -ε < ⟪x u, x v⟫_ℝ := by
  classical
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℝ H
  let a (v : V) (i : I) := b.repr (x v) i
  let δ := min 1 (ε / 3)
  have hδ : 0 < δ := by unfold δ; positivity
  have happ (v : V) : ∃ t : Finset I, ‖(∑ i ∈ t, a v i • b i) - x v‖ < δ := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (b.hasSum_repr (x v)) δ hδ).exists
  choose s hs using happ
  let z (v : V) := ∑ i ∈ s v, a v i • b i
  have herr (v : V) : ‖z v - x v‖ < ε / 3 := lt_of_lt_of_le (hs v) (min_le_right _ _)
  have hz (v : V) : ‖z v‖ ≤ 2 := by
    have h := norm_add_le (z v - x v) (x v)
    rw [sub_add_cancel, hx] at h
    have h' : ‖z v - x v‖ < 1 := lt_of_lt_of_le (hs v) (min_le_left _ _)
    linarith
  obtain ⟨c, hc⟩ := signColors e s a
  refine ⟨c, fun u v huv => ?_⟩
  have hpos : 0 ≤ ⟪z u, z v⟫_ℝ := by
    unfold z
    rw [sum_inner]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [inner_sum]
    refine Finset.sum_nonneg fun j hj => ?_
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · subst j
      simpa using hc u v huv i hi hj
    · simp [hij]
  have h₁ := real_inner_le_norm (z u - x u) (x v)
  rw [inner_sub_left, hx, mul_one] at h₁
  have h₂ := (real_inner_le_norm (z u) (z v - x v)).trans
    (mul_le_mul_of_nonneg_right (hz u) (norm_nonneg _))
  rw [inner_sub_right] at h₂
  linarith [herr u, herr v]

-- Extend the finite representations by zero outside their vertex sets.
private theorem finiteFamilies (G : SimpleGraph V) {t : ℝ}
    (h : ∀ S : Finset V, VectorColor (G.induce (S : Set V)) t) (S : Finset V) :
    ∃ d : ℕ, ∃ z : V → EuclideanSpace ℝ (Fin d),
      (∀ v, ‖z v‖ ≤ 1) ∧ (∀ v ∈ S, ‖z v‖ = 1) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ⟪z u, z v⟫_ℝ ≤ -1 / (t - 1) := by
  classical
  obtain ⟨d, y, hy, ha⟩ := h S
  let z (v : V) : EuclideanSpace ℝ (Fin d) :=
    if hv : v ∈ S then WithLp.toLp 2 (y ⟨v, hv⟩) else 0
  have he (v : V) (hv : v ∈ S) : ‖z v‖ = 1 := by
    have hsq : ‖z v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [z, dif_pos hv]
      exact hy ⟨v, hv⟩
    nlinarith [norm_nonneg (z v)]
  refine ⟨d, z, ?_, he, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · exact (he v hv).le
    · simp [z, hv]
  · intro u hu v hv huv
    simp only [z, dif_pos hu, dif_pos hv, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Pi.star_apply, star_trivial, mul_comm]
    exact ha ⟨u, hu⟩ ⟨v, hv⟩ huv

-- Take the ultralimit directly on formal linear combinations of vertices.
private theorem gramCore (G : SimpleGraph V) {t : ℝ}
    (h : ∀ S : Finset V, VectorColor (G.induce (S : Set V)) t) :
    ∃ B : PreInnerProductSpace.Core ℝ (V →₀ ℝ),
      (∀ v, B.inner (.single v 1) (.single v 1) = 1) ∧
      ∀ u v, G.Adj u v → B.inner (.single u 1) (.single v 1) ≤ -1 / (t - 1) := by
  classical
  choose d z hz hunit hadj using finiteFamilies G h
  let L (S : Finset V) := Finsupp.linearCombination ℝ (z S)
  let M (x : V →₀ ℝ) := ∑ i ∈ x.support, ‖x i‖
  have hM (x : V →₀ ℝ) (S : Finset V) : ‖L S x‖ ≤ M x := by
    change ‖∑ i ∈ x.support, x i • z S i‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hz S i)
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have hmem (v : V) : ∀ᶠ S in (U : Filter (Finset V)), v ∈ S :=
    (eventually_finset_mem_atTop v).filter_mono (Ultrafilter.of_le _)
  have hlim (x y : V →₀ ℝ) : ∃ r : ℝ,
      Tendsto (fun S => ⟪L S x, L S y⟫_ℝ) (U : Filter (Finset V)) (𝓝 r) := by
    let f (S : Finset V) := ⟪L S x, L S y⟫_ℝ
    let m := M x * M y
    have hI : Set.Icc (-m) m ∈ Ultrafilter.map f U := by
      apply Ultrafilter.mem_map.mpr
      refine Filter.Eventually.of_forall fun S => ?_
      exact abs_le.mp ((abs_real_inner_le_norm (L S x) (L S y)).trans
        (mul_le_mul (hM x S) (hM y S) (norm_nonneg _) ((norm_nonneg _).trans (hM x S))))
    obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hI
    exact ⟨r, hr⟩
  choose B hB using hlim
  let core : PreInnerProductSpace.Core ℝ (V →₀ ℝ) := {
    inner := B
    conj_inner_symm := by
      intro x y
      change B y x = B x y
      exact tendsto_nhds_unique_of_eventuallyEq (hB y x) (hB x y)
        (Eventually.of_forall fun S => real_inner_comm (L S x) (L S y))
    re_inner_nonneg := fun x => ge_of_tendsto' (hB x x) (fun _ => real_inner_self_nonneg)
    add_left := by
      intro x y w
      apply tendsto_nhds_unique_of_eventuallyEq (hB (x + y) w) ((hB x w).add (hB y w))
      exact Eventually.of_forall fun S => by simp only [map_add, inner_add_left]
    smul_left := by
      intro x y r
      change B (r • x) y = r * B x y
      apply tendsto_nhds_unique_of_eventuallyEq (hB (r • x) y) ((hB x y).const_mul r)
      exact Eventually.of_forall fun S => by simp only [map_smul, real_inner_smul_left] }
  refine ⟨core, ?_, ?_⟩
  · intro v
    apply tendsto_nhds_unique_of_eventuallyEq (hB (.single v 1) (.single v 1)) tendsto_const_nhds
    filter_upwards [hmem v] with S hv
    simp [L, hunit S v hv]
  · intro u v huv
    apply le_of_tendsto (hB (.single u 1) (.single v 1))
    filter_upwards [hmem u, hmem v] with S hu hv
    simpa [L] using hadj S u hu v hv huv

end VectorBound

open VectorBound UniformSpace

theorem solution {V : Type*} (G : SimpleGraph V) (hV : Nonempty (V ↪ ℝ))
    (h : ∃ t : ℝ, 1 < t ∧ ∀ S : Finset V, VectorColor (G.induce (S : Set V)) t) :
    ∃ color : V → ℕ, ∀ u v, G.Adj u v → color u ≠ color v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨B, hd, ha⟩ := gramCore G h
  let : PreInnerProductSpace.Core ℝ (V →₀ ℝ) := B
  let : SeminormedAddCommGroup (V →₀ ℝ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (V →₀ ℝ) := InnerProductSpace.ofCore B
  let x (v : V) : Completion (V →₀ ℝ) := ↑(Finsupp.single v (1 : ℝ))
  have hinner (u v : V) : ⟪x u, x v⟫_ℝ = B.inner (.single u 1) (.single v 1) :=
    Completion.inner_coe _ _
  have hx (v : V) : ‖x v‖ = 1 := by
    have hs := (hinner v v).trans (hd v)
    rw [real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (x v)]
  obtain ⟨c, hc⟩ := hilbertColor hV.some x hx (1 / (t - 1)) (by positivity)
  refine ⟨c, fun u v huv heq => ?_⟩
  have hlt := hc u v heq
  rw [hinner, ← neg_div] at hlt
  exact (ha u v huv).not_gt hlt
