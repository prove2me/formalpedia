-- Prove2me | solution 2 for LefebvreVariations.klee_walkup_five_ten_diameter_le_five
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T10:44:18.296017+00:00
-- url     : https://prove2.me/submissions/26893194-76b7-4ebc-b8e7-9e7da7c9b156

import Theorems.hex_85.hex_da.Thm_Hirsch_face_connected
import Theorems.hex_f8.hex_7c.Thm_KleeWalkup67_FiveStep_parallel_simple_lift
import Theorems.hex_cc.hex_fe.Thm_KleeWalkup67_FiveStep_five_step_incidence_bound
import Mathlib
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_12.hex_ef.Thm_Hirsch_vertex_tight_rows_span

/- The tight-row and basic-feasible-solution facts below are adapted from the public
   Prove2Me solutions to Klee--Walkup Proposition 4.1 and Hirsch.graph_connected_general. -/
open scoped RealInnerProductSpace
open Hirsch KleeWalkup67.FiveStep
namespace FivePerturbFacts
variable {d n : ℕ}

noncomputable def tightFinset {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ⟪a i, z⟫ = b i)

lemma mem_tightFinset {d n : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)}
    {b : Fin n → ℝ} {z : EuclideanSpace ℝ (Fin d)} {i : Fin n} :
    i ∈ tightFinset a b z ↔ ⟪a i, z⟫ = b i := by
  classical
  simp [tightFinset]

lemma coe_tightFinset {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (tightFinset a b z : Set (Fin n)) = TightSet a b z := by
  ext i
  simp [mem_tightFinset, TightSet]

lemma card_tightFinset_eq_ncard {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (tightFinset a b z).card = (TightSet a b z).ncard := by
  rw [← coe_tightFinset, Set.ncard_coe_finset]

lemma hpoly_convex {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e1 : s * ⟪a i, x⟫ ≤ s * b i := mul_le_mul_of_nonneg_left h1 hs
  have e2 : t * ⟪a i, y⟫ ≤ t * b i := mul_le_mul_of_nonneg_left h2 ht
  have e3 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
  linarith

lemma faceOf_convex {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : Convex ℝ (faceOf a b I) := by
  intro x hx y hy s t hs ht hst
  refine ⟨hpoly_convex a b hx.1 hy.1 hs ht hst, ?_⟩
  intro i hi
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2 i hi, hy.2 i hi,
    ← add_mul, hst, one_mul]

lemma isExtreme_faceOf {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsExtreme ℝ (Hirsch.Hpoly a b) (faceOf a b I) := by
  refine ⟨fun _ hz => hz.1, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ z hz ⟨p, q, hp, hq, hpq, hcomb⟩
  refine ⟨hx₁, ?_⟩
  intro i hi
  have hzi : ⟪a i, z⟫ = b i := hz.2 i hi
  have h1 : ⟪a i, x₁⟫ ≤ b i := hx₁ i
  have h2 : ⟪a i, x₂⟫ ≤ b i := hx₂ i
  have hlin : p * ⟪a i, x₁⟫ + q * ⟪a i, x₂⟫ = b i := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb, hzi]
  by_contra hne1
  have hlt1 : ⟪a i, x₁⟫ < b i := lt_of_le_of_ne h1 hne1
  have hm1 : p * ⟪a i, x₁⟫ < p * b i := mul_lt_mul_of_pos_left hlt1 hp
  have hm2 : q * ⟪a i, x₂⟫ ≤ q * b i := mul_le_mul_of_nonneg_left h2 hq.le
  have hm3 : p * b i + q * b i = b i := by rw [← add_mul, hpq, one_mul]
  linarith

lemma adj_right_mem_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    {a b : E} (h : Hirsch.Adj P a b) : b ∈ Set.extremePoints ℝ P := by
  have hb : b ∈ Set.extremePoints ℝ (segment ℝ a b) := by
    refine ⟨right_mem_segment ℝ a b, ?_⟩
    rintro x hx y hy ⟨p, q, hp, hq, hpq, hxy⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h.1)
    rw [segment_eq_image'] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    have hb' : b = a + (1 : ℝ) • (b - a) := by module
    have hcomb : p • (a + s • (b - a)) + q • (a + t • (b - a))
        = a + (p * s + q * t) • (b - a) := by
      calc p • (a + s • (b - a)) + q • (a + t • (b - a))
          = (p + q) • a + (p * s + q * t) • (b - a) := by module
        _ = a + (p * s + q * t) • (b - a) := by rw [hpq]; module
    have hb2 : a + (p * s + q * t) • (b - a) = b := by rw [← hcomb]; exact hxy
    have hco : p * s + q * t = 1 := by
      have h3 : ((p * s + q * t) - 1) • (b - a) = 0 := by
        have e1 : ((p * s + q * t) - 1) • (b - a)
            = (a + (p * s + q * t) • (b - a)) - (a + (1 : ℝ) • (b - a)) := by module
        rw [e1, hb2, ← hb', sub_self]
      rcases smul_eq_zero.mp h3 with h4 | h4
      · linarith [sub_eq_zero.mp h4]
      · exact absurd h4 hba
    have hs1 : s = 1 := by
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    rw [hs1]
    module
  have hex := h.2.extremePoints_eq (𝕜 := ℝ)
  rw [hex] at hb
  exact hb.2

lemma step_into_hpoly {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {v u : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Hirsch.Hpoly a b)
    (hu : ∀ i ∈ tightFinset a b v, ⟪a i, u⟫ ≤ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → v + ε • u ∈ Hirsch.Hpoly a b := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < ⟪a i, u⟫)
  have hS_pos : ∀ i ∈ S, 0 < (b i - ⟪a i, v⟫) / ⟪a i, u⟫ := by
    intro i hi
    have hiu : 0 < ⟪a i, u⟫ := (Finset.mem_filter.mp hi).2
    have hnot : i ∉ tightFinset a b v := fun hm => by linarith [hu i hm]
    have hne : ⟪a i, v⟫ ≠ b i := by rwa [mem_tightFinset] at hnot
    have hlt : ⟪a i, v⟫ < b i := lt_of_le_of_ne (hv i) hne
    exact div_pos (sub_pos.mpr hlt) hiu
  by_cases hSne : S.Nonempty
  · let ε₀ : ℝ := S.inf' hSne (fun i => (b i - ⟪a i, v⟫) / ⟪a i, u⟫)
    have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hSne).mpr hS_pos
    refine ⟨ε₀, hε₀, ?_⟩
    intro ε hε_pos hε_le i
    rw [inner_add_right, real_inner_smul_right]
    rcases lt_or_ge 0 ⟪a i, u⟫ with hpos | hnonpos
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      have h1 : ε ≤ (b i - ⟪a i, v⟫) / ⟪a i, u⟫ := hε_le.trans (Finset.inf'_le _ hiS)
      have h2 : ε * ⟪a i, u⟫ ≤ b i - ⟪a i, v⟫ := (le_div_iff₀ hpos).mp h1
      linarith
    · have hmul : ε * ⟪a i, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hnonpos
      linarith [hv i]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro ε hε_pos _ i
    rw [inner_add_right, real_inner_smul_right]
    have hnonpos : ⟪a i, u⟫ ≤ 0 := by
      by_contra hlt
      push Not at hlt
      exact hSne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
    have hmul : ε * ⟪a i, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hnonpos
    linarith [hv i]

noncomputable def tightLinearMap {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (tightFinset a b v → ℝ) where
  toFun w i := ⟪a i.1, w⟫
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' r x := by ext i; simp [real_inner_smul_right]

noncomputable def tightEquiv {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard : (TightSet a b v).ncard = d) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (tightFinset a b v → ℝ) := by
  let f := tightLinearMap a b v
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : x - y = 0 := by
      refine Hirsch.vertex_tight_rows_span d n a b v hv (x - y) ?_
      intro j hj
      have hfj := congr_fun hxy ⟨j, mem_tightFinset.mpr hj⟩
      dsimp [f, tightLinearMap] at hfj
      rw [inner_sub_right, hfj, sub_self]
    exact sub_eq_zero.mp h0
  have hcard_fin : (tightFinset a b v).card = d := by
    rw [card_tightFinset_eq_ncard, hcard]
  have hfr_dom : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hfr_cod : Module.finrank ℝ (tightFinset a b v → ℝ) = d := by
    simp [hcard_fin]
  have hker : Module.finrank ℝ (LinearMap.ker f) = 0 :=
    Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hrng : Module.finrank ℝ (LinearMap.range f) =
      Module.finrank ℝ (tightFinset a b v → ℝ) := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hsurj : Function.Surjective f :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrng)
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

def zeroOnSubmodule {n : ℕ} (T J : Finset (Fin n)) : Submodule ℝ (T → ℝ) where
  carrier := {f | ∀ i : T, i.1 ∈ J → f i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hf i hi := by simp [hf i hi]

noncomputable def zeroOnEquivSdiff {n : ℕ} (T J : Finset (Fin n)) :
    zeroOnSubmodule T J ≃ₗ[ℝ] ((T \ J : Finset (Fin n)) → ℝ) := by
  classical
  refine
    { toFun := fun f k => f.1 ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩
      invFun := fun g =>
        ⟨fun i => if hi : i.1 ∈ J then 0 else g ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩,
          fun i hi => dif_pos hi⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    ext i
    by_cases hi : i.1 ∈ J
    · simp [hi, f.2 i hi]
    · simp [hi]
  · intro g
    ext k
    have hk : k.1 ∉ J := (Finset.mem_sdiff.mp k.2).2
    simp [hk]

lemma finrank_zeroOn_comap {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard : (TightSet a b v).ncard = d)
    (J : Finset (Fin n)) (hJT : J ⊆ tightFinset a b v) :
    Module.finrank ℝ ((zeroOnSubmodule (tightFinset a b v) J).comap
      (tightEquiv a b hv hcard).toLinearMap) = d - J.card := by
  classical
  let E := tightEquiv a b hv hcard
  let M := zeroOnSubmodule (tightFinset a b v) J
  let e1 : M.comap E.toLinearMap ≃ₗ[ℝ] M :=
    { toFun := fun x => ⟨E x.1, x.2⟩
      invFun := fun y => ⟨E.symm y.1, by simp [M, y.2]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  change Module.finrank ℝ (M.comap E.toLinearMap) = d - J.card
  rw [e1.finrank_eq, (zeroOnEquivSdiff (tightFinset a b v) J).finrank_eq,
    Module.finrank_pi, Fintype.card_coe]
  have hcard_T : (tightFinset a b v).card = d := by
    rw [card_tightFinset_eq_ncard, hcard]
  have h := Finset.card_sdiff_add_card_eq_card hJT
  omega

lemma finrank_span_singleton_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
  let f : ℝ →ₗ[ℝ] E :=
    { toFun := fun t => t • v
      map_add' := fun s t => add_smul s t v
      map_smul' := fun r t => by simp [mul_smul] }
  have hle : (ℝ ∙ v) ≤ LinearMap.range f := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨1, one_smul ℝ v⟩
  calc Module.finrank ℝ (ℝ ∙ v)
      ≤ Module.finrank ℝ (LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le f
    _ = 1 := Module.finrank_self ℝ

lemma adj_inter_tightFinset_card {d n : ℕ} (hd : 1 ≤ d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard_u : (TightSet a b u).ncard = d)
    (hadj : Hirsch.Adj (Hirsch.Hpoly a b) u v) :
    (tightFinset a b u ∩ tightFinset a b v).card = d - 1 := by
  classical
  have hTu : (tightFinset a b u).card = d := by
    rw [card_tightFinset_eq_ncard, hcard_u]
  have hle : (tightFinset a b u ∩ tightFinset a b v).card ≤ d - 1 := by
    by_contra hgt
    push Not at hgt
    have hge : (tightFinset a b u).card ≤ (tightFinset a b u ∩ tightFinset a b v).card := by omega
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hge
    have hsub : tightFinset a b u ⊆ tightFinset a b v := by
      rw [← heq]
      exact Finset.inter_subset_right
    have hv_eq_u : v - u = 0 := by
      refine Hirsch.vertex_tight_rows_span d n a b u hu (v - u) ?_
      intro j hj
      have hjv : ⟪a j, v⟫ = b j := mem_tightFinset.mp (hsub (mem_tightFinset.mpr hj))
      rw [inner_sub_right, hjv, hj, sub_self]
    exact hadj.1 (sub_eq_zero.mp hv_eq_u).symm
  have hge : d - 1 ≤ (tightFinset a b u ∩ tightFinset a b v).card := by
    by_contra hlt
    push Not at hlt
    let J := tightFinset a b u ∩ tightFinset a b v
    have hJU : J ⊆ tightFinset a b u := Finset.inter_subset_left
    let E := tightEquiv a b hu hcard_u
    let N := (zeroOnSubmodule (tightFinset a b u) J).comap E.toLinearMap
    have hfrN : Module.finrank ℝ N = d - J.card :=
      finrank_zeroOn_comap a b hu hcard_u J hJU
    have hfrN_ge2 : 2 ≤ Module.finrank ℝ N := by
      rw [hfrN]
      dsimp [J]
      omega
    have hfrL : Module.finrank ℝ (ℝ ∙ (v - u)) ≤ 1 := finrank_span_singleton_le_one (v - u)
    have hnot_le : ¬ (N ≤ (ℝ ∙ (v - u))) := by
      intro hle'
      have := Submodule.finrank_mono hle'
      omega
    obtain ⟨e, heN, he_not⟩ : ∃ e ∈ N, e ∉ (ℝ ∙ (v - u)) := by
      by_contra hall
      push Not at hall
      exact hnot_le hall
    let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hm_seg : m ∈ segment ℝ u v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_P : m ∈ Hirsch.Hpoly a b :=
      hpoly_convex a b hu.1 hv.1 (by norm_num) (by norm_num) (by norm_num)
    have hTm : tightFinset a b m = J := by
      ext i
      simp only [mem_tightFinset, J, Finset.mem_inter]
      have h1 : ⟪a i, u⟫ ≤ b i := hu.1 i
      have h2 : ⟪a i, v⟫ ≤ b i := hv.1 i
      have hexp : ⟪a i, m⟫ = (1 / 2 : ℝ) * ⟪a i, u⟫ + (1 / 2 : ℝ) * ⟪a i, v⟫ := by
        dsimp [m]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [hexp]
      constructor
      · intro hm_eq
        constructor <;> linarith
      · rintro ⟨hu_eq, hv_eq⟩
        linarith
    have he_zero : ∀ i ∈ tightFinset a b m, ⟪a i, e⟫ = 0 := by
      rw [hTm]
      intro i hi
      exact heN ⟨i, hJU hi⟩ hi
    have hne_zero : ∀ i ∈ tightFinset a b m, ⟪a i, -e⟫ ≤ 0 := by
      intro i hi
      rw [inner_neg_right, he_zero i hi, neg_zero]
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := step_into_hpoly a b hm_P (fun i hi => (he_zero i hi).le)
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := step_into_hpoly a b hm_P hne_zero
    let ε := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    have hz_pos : m + ε • e ∈ Hirsch.Hpoly a b := hε₁ ε hε_pos (min_le_left _ _)
    have hz_neg : m + ε • (-e) ∈ Hirsch.Hpoly a b := hε₂ ε hε_pos (min_le_right _ _)
    have hm_open : m ∈ openSegment ℝ (m + ε • e) (m + ε • (-e)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have hz_seg : m + ε • e ∈ segment ℝ u v :=
      hadj.2.2 hz_pos hz_neg hm_seg hm_open
    rw [segment_eq_image'] at hz_seg
    obtain ⟨t, _, htz⟩ := hz_seg
    dsimp only at htz
    have hrel : ε • e = (t - 1 / 2) • (v - u) := by
      calc ε • e
          = (m + ε • e) - m := by module
        _ = (u + t • (v - u)) - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by rw [← htz]
        _ = (t - 1 / 2) • (v - u) := by module
    have he_mem : e ∈ (ℝ ∙ (v - u)) := by
      have h1 : (t - 1 / 2) • (v - u) ∈ (ℝ ∙ (v - u)) :=
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      rw [← hrel] at h1
      have h2 := Submodule.smul_mem (ℝ ∙ (v - u)) ε⁻¹ h1
      rwa [inv_smul_smul₀ (ne_of_gt hε_pos)] at h2
    exact he_not he_mem
  omega

end FivePerturbFacts

open scoped RealInnerProductSpace
open KleeWalkup67.FiveStep FivePerturbFacts
namespace FiveBridgeFacts

lemma dim_faceOf_at_simple_vertex {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard : (TightSet a b v).ncard = d)
    (J : Finset (Fin n)) (hvJ : v ∈ faceOf a b J) :
    J ⊆ tightFinset a b v ∧ dim (faceOf a b J) = d - J.card := by
  classical
  have hJT : J ⊆ tightFinset a b v := fun i hi => mem_tightFinset.mpr (hvJ.2 i hi)
  refine ⟨hJT, ?_⟩
  let E := tightEquiv a b hv hcard
  let M := zeroOnSubmodule (tightFinset a b v) J
  have hdir : (affineSpan ℝ (faceOf a b J)).direction = M.comap E.toLinearMap := by
    apply le_antisymm
    · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro w ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      intro i hi
      change ⟪a i.1, z₁ - z₂⟫ = 0
      rw [inner_sub_right, hz₁.2 i.1 hi, hz₂.2 i.1 hi, sub_self]
    · intro w hw
      rw [direction_affineSpan]
      let g₀ : tightFinset a b v → ℝ := fun k => if k.1 ∈ J then 0 else -1 - |E w k|
      let g₁ : tightFinset a b v → ℝ := g₀ + E w
      let u₀ := E.symm g₀
      let u₁ := E.symm g₁
      have hu₀_le : ∀ i ∈ tightFinset a b v, ⟪a i, u₀⟫ ≤ 0 := by
        intro i hi
        have heq : ⟪a i, u₀⟫ = g₀ ⟨i, hi⟩ := by
          change E u₀ ⟨i, hi⟩ = g₀ ⟨i, hi⟩
          simp [u₀]
        rw [heq]
        dsimp [g₀]
        split_ifs
        · exact le_rfl
        · linarith [abs_nonneg (E w ⟨i, hi⟩)]
      have hu₁_le : ∀ i ∈ tightFinset a b v, ⟪a i, u₁⟫ ≤ 0 := by
        intro i hi
        have heq : ⟪a i, u₁⟫ = g₁ ⟨i, hi⟩ := by
          change E u₁ ⟨i, hi⟩ = g₁ ⟨i, hi⟩
          simp [u₁]
        rw [heq]
        dsimp [g₁, g₀]
        split_ifs with hJ
        · have hw0 : E w ⟨i, hi⟩ = 0 := hw ⟨i, hi⟩ hJ
          linarith
        · linarith [le_abs_self (E w ⟨i, hi⟩)]
      obtain ⟨ε₀, hε₀_pos, hε₀⟩ := step_into_hpoly a b hv.1 hu₀_le
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := step_into_hpoly a b hv.1 hu₁_le
      let ε := min ε₀ ε₁
      have hε_pos : 0 < ε := lt_min hε₀_pos hε₁_pos
      have hz₀ : v + ε • u₀ ∈ faceOf a b J := by
        refine ⟨hε₀ ε hε_pos (min_le_left _ _), ?_⟩
        intro i hi
        have hiT : i ∈ tightFinset a b v := hJT hi
        have heq : ⟪a i, u₀⟫ = g₀ ⟨i, hiT⟩ := by
          change E u₀ ⟨i, hiT⟩ = g₀ ⟨i, hiT⟩
          simp [u₀]
        rw [inner_add_right, real_inner_smul_right, hvJ.2 i hi, heq]
        simp [g₀, hi]
      have hz₁ : v + ε • u₁ ∈ faceOf a b J := by
        refine ⟨hε₁ ε hε_pos (min_le_right _ _), ?_⟩
        intro i hi
        have hiT : i ∈ tightFinset a b v := hJT hi
        have heq : ⟪a i, u₁⟫ = g₁ ⟨i, hiT⟩ := by
          change E u₁ ⟨i, hiT⟩ = g₁ ⟨i, hiT⟩
          simp [u₁]
        have hw0 : E w ⟨i, hiT⟩ = 0 := hw ⟨i, hiT⟩ hi
        rw [inner_add_right, real_inner_smul_right, hvJ.2 i hi, heq]
        simp [g₁, g₀, hi, hw0]
      have hmem : (v + ε • u₁) -ᵥ (v + ε • u₀) ∈ vectorSpan ℝ (faceOf a b J) :=
        vsub_mem_vectorSpan ℝ hz₁ hz₀
      have hdiff : (v + ε • u₁) -ᵥ (v + ε • u₀) = ε • w := by
        have hu10 : u₁ - u₀ = w := by
          dsimp [u₁, u₀, g₁]
          rw [map_add, add_sub_cancel_left, E.symm_apply_apply]
        calc (v + ε • u₁) - (v + ε • u₀)
            = ε • (u₁ - u₀) := by module
          _ = ε • w := by rw [hu10]
      rw [hdiff] at hmem
      have hsmul := Submodule.smul_mem (vectorSpan ℝ (faceOf a b J)) ε⁻¹ hmem
      rwa [inv_smul_smul₀ (ne_of_gt hε_pos)] at hsmul
  unfold dim
  rw [hdir]
  exact finrank_zeroOn_comap a b hv hcard J hJT

lemma finrank_span_singleton_eq_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v) = 1 := by
  let f0 : ℝ →ₗ[ℝ] (ℝ ∙ v) :=
    { toFun := fun t => ⟨t • v, Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v)⟩
      map_add' := fun s t => by ext; exact add_smul s t v
      map_smul' := fun r t => by ext; simp [mul_smul] }
  let f : ℝ ≃ₗ[ℝ] (ℝ ∙ v) :=
    LinearEquiv.ofBijective f0
      ⟨fun s t hst => by
          have h1 : (s - t) • v = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact congr_arg Subtype.val hst
          rcases smul_eq_zero.mp h1 with h2 | h2
          · exact sub_eq_zero.mp h2
          · exact absurd h2 hv,
        fun ⟨w, hw⟩ => by
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
          exact ⟨t, rfl⟩⟩
  rw [← f.finrank_eq, Module.finrank_self]

lemma reach_one_of_inter_card_ge {d n : ℕ} (hd : 1 ≤ d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hp₁ : p₁ ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hp₂ : p₂ ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard₁ : (TightSet a b p₁).ncard = d)
    (hinter : d - 1 ≤ (tightFinset a b p₁ ∩ tightFinset a b p₂).card) :
    Hirsch.Reach (Hirsch.Hpoly a b) 1 p₁ p₂ := by
  classical
  by_cases hp_eq : p₁ = p₂
  · subst hp_eq
    exact ⟨fun _ => p₁, rfl, rfl, fun i _ => Or.inl rfl⟩
  have hTp₁ : (tightFinset a b p₁).card = d := by
    rw [card_tightFinset_eq_ncard, hcard₁]
  have hle : (tightFinset a b p₁ ∩ tightFinset a b p₂).card ≤ d - 1 := by
    by_contra hgt
    push Not at hgt
    have hge : (tightFinset a b p₁).card ≤ (tightFinset a b p₁ ∩ tightFinset a b p₂).card := by
      omega
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hge
    have hsub : tightFinset a b p₁ ⊆ tightFinset a b p₂ := by
      rw [← heq]
      exact Finset.inter_subset_right
    have hdiff0 : p₂ - p₁ = 0 := by
      refine Hirsch.vertex_tight_rows_span d n a b p₁ hp₁ (p₂ - p₁) ?_
      intro j hj
      have hj2 : ⟪a j, p₂⟫ = b j := mem_tightFinset.mp (hsub (mem_tightFinset.mpr hj))
      rw [inner_sub_right, hj2, hj, sub_self]
    exact hp_eq (sub_eq_zero.mp hdiff0).symm
  have hcard_eq : (tightFinset a b p₁ ∩ tightFinset a b p₂).card = d - 1 := by omega
  let J := tightFinset a b p₁ ∩ tightFinset a b p₂
  let E := faceOf a b J
  have hp₁E : p₁ ∈ E :=
    ⟨hp₁.1, fun i hi => mem_tightFinset.mp (Finset.inter_subset_left hi)⟩
  have hp₂E : p₂ ∈ E :=
    ⟨hp₂.1, fun i hi => mem_tightFinset.mp (Finset.inter_subset_right hi)⟩
  have hdimE : dim E = 1 := by
    have hdE := (dim_faceOf_at_simple_vertex a b hp₁ hcard₁ J hp₁E).2
    change dim (faceOf a b J) = 1
    rw [hdE]
    dsimp [J]
    omega
  have hE_eq : E = segment ℝ p₁ p₂ := by
    apply Set.Subset.antisymm
    · have hsub_span : (ℝ ∙ (p₂ - p₁)) ≤ (affineSpan ℝ E).direction := by
        rw [Submodule.span_singleton_le_iff_mem, direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hp₂E hp₁E
      have hne_sub : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hp_eq)
      have hfr1 : Module.finrank ℝ (ℝ ∙ (p₂ - p₁)) = 1 :=
        finrank_span_singleton_eq_one hne_sub
      have hdir_eq : (ℝ ∙ (p₂ - p₁)) = (affineSpan ℝ E).direction :=
        Submodule.eq_of_le_of_finrank_eq hsub_span (hfr1.trans hdimE.symm)
      intro z hz
      have hz_dir : z - p₁ ∈ (ℝ ∙ (p₂ - p₁)) := by
        rw [hdir_eq, direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hz hp₁E
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz_dir
      have hz_comb : z = (1 - t) • p₁ + t • p₂ := by
        have hz' : z = p₁ + (z - p₁) := by module
        rw [hz', ← ht]
        module
      have ht0 : 0 ≤ t := by
        by_contra hlt
        push Not at hlt
        have hden : 0 < 1 - t := by linarith
        have hopen : p₁ ∈ openSegment ℝ z p₂ := by
          refine ⟨1 / (1 - t), (-t) / (1 - t), div_pos one_pos hden,
            div_pos (by linarith) hden, by field_simp; ring, ?_⟩
          rw [hz_comb, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
          have hc1 : (1 / (1 - t)) * (1 - t) = (1 : ℝ) := by field_simp
          have hc2 : (1 / (1 - t)) * t + (-t) / (1 - t) = (0 : ℝ) := by field_simp; ring
          rw [hc1, hc2, one_smul, zero_smul, add_zero]
        have hzp₁ : z = p₁ := hp₁.2 hz.1 hp₂.1 hopen
        rw [hzp₁, sub_self] at ht
        rcases smul_eq_zero.mp ht with ht_z | hsub_z
        · linarith
        · exact hne_sub hsub_z
      have ht1 : t ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have ht_pos : 0 < t := by linarith
        have hopen : p₂ ∈ openSegment ℝ p₁ z := by
          refine ⟨(t - 1) / t, 1 / t, div_pos (by linarith) ht_pos,
            div_pos one_pos ht_pos, by field_simp; ring, ?_⟩
          rw [hz_comb, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
          have hc1 : (t - 1) / t + (1 / t) * (1 - t) = (0 : ℝ) := by field_simp; ring
          have hc2 : (1 / t) * t = (1 : ℝ) := by field_simp
          rw [hc1, hc2, zero_smul, zero_add, one_smul]
        exact hp_eq (hp₂.2 hp₁.1 hz.1 hopen)
      exact ⟨1 - t, t, by linarith, ht0, by ring, hz_comb.symm⟩
    · exact (faceOf_convex a b J).segment_subset hp₁E hp₂E
  have hadj : Hirsch.Adj (Hirsch.Hpoly a b) p₁ p₂ :=
    ⟨hp_eq, hE_eq ▸ isExtreme_faceOf a b J⟩
  refine ⟨fun j => if j = 0 then p₁ else p₂, by simp, by simp, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  exact Or.inr (by simpa using hadj)

lemma exists_bounded_edge_from_simple_vertex {d n : ℕ} (hd : 2 ≤ d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx_ext : x ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hx_ncard : (TightSet a b x).ncard = d) {i₀ : Fin n} (hi₀ : i₀ ∈ tightFinset a b x) :
    ∃ x' ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b),
      x' ≠ x ∧ IsFace a b (segment ℝ x x') ∧ dim (segment ℝ x x') = 1 ∧
      tightFinset a b x \ {i₀} ⊆ tightFinset a b x' ∧ i₀ ∉ tightFinset a b x' ∧
      faceOf a b ((tightFinset a b x).erase i₀) = segment ℝ x x' := by
  classical
  have hTx_card : (tightFinset a b x).card = d := by rw [card_tightFinset_eq_ncard, hx_ncard]
  let J₀ : Finset (Fin n) := (tightFinset a b x).erase i₀
  have hJ₀_card : J₀.card = d - 1 := by
    rw [Finset.card_erase_of_mem hi₀, hTx_card]
  have hx_J₀ : x ∈ faceOf a b J₀ :=
    ⟨hx_ext.1, fun j hj => mem_tightFinset.mp (Finset.erase_subset i₀ _ hj)⟩
  have hdim_J₀ : dim (faceOf a b J₀) = 1 := by
    have hdJ := (dim_faceOf_at_simple_vertex a b hx_ext hx_ncard J₀ hx_J₀).2
    rw [hdJ, hJ₀_card]
    omega
  let E_x := tightEquiv a b hx_ext hx_ncard
  let e : EuclideanSpace ℝ (Fin d) := E_x.symm (fun k => if k.1 = i₀ then -1 else 0)
  have he_eval : ∀ j : Fin n, ∀ hj : j ∈ tightFinset a b x,
      ⟪a j, e⟫ = if j = i₀ then -1 else 0 := by
    intro j hj
    change E_x e ⟨j, hj⟩ = if j = i₀ then -1 else 0
    simp [e]
  have he_J₀ : ∀ j ∈ J₀, ⟪a j, e⟫ = 0 := by
    intro j hj
    obtain ⟨hjne, hjTx⟩ := Finset.mem_erase.mp hj
    rw [he_eval j hjTx, if_neg hjne]
  have he_i₀ : ⟪a i₀, e⟫ = -1 := by
    rw [he_eval i₀ hi₀, if_pos rfl]
  have he_ne : e ≠ 0 := by
    intro he0
    rw [he0, inner_zero_right] at he_i₀
    norm_num at he_i₀
  have he_le : ∀ j ∈ tightFinset a b x, ⟪a j, e⟫ ≤ 0 := by
    intro j hj
    rw [he_eval j hj]
    split_ifs <;> linarith
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := step_into_hpoly a b hx_ext.1 he_le
  let S_ray : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • e ∈ Hirsch.Hpoly a b}
  have h0_S : (0 : ℝ) ∈ S_ray := ⟨le_rfl, by simpa using hx_ext.1⟩
  have hε₀_S : ε₀ ∈ S_ray := ⟨hε₀_pos.le, hε₀ ε₀ hε₀_pos le_rfl⟩
  have hbdd : BddAbove S_ray := by
    obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have he_norm : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
    refine ⟨(R + ‖x‖) / ‖e‖, ?_⟩
    rintro t ⟨ht0, hxt⟩
    have hnorm_xt : ‖x + t • e‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hxt
    have hte : t * ‖e‖ ≤ R + ‖x‖ := by
      calc t * ‖e‖
          = ‖t • e‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
        _ = ‖(x + t • e) - x‖ := by congr 1; module
        _ ≤ ‖x + t • e‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ R + ‖x‖ := by linarith
    exact (le_div_iff₀ he_norm).mpr hte
  let tstar : ℝ := sSup S_ray
  have htstar_pos : 0 < tstar := lt_of_lt_of_le hε₀_pos (le_csSup hbdd hε₀_S)
  let x' : EuclideanSpace ℝ (Fin d) := x + tstar • e
  have hx'_P : x' ∈ Hirsch.Hpoly a b := by
    intro i
    dsimp [x']
    rw [inner_add_right, real_inner_smul_right]
    rcases lt_or_ge 0 ⟪a i, e⟫ with hpos | hnonpos
    · have hub : tstar ≤ (b i - ⟪a i, x⟫) / ⟪a i, e⟫ := by
        refine csSup_le ⟨0, h0_S⟩ ?_
        rintro t ⟨_, hxt⟩
        have hti : ⟪a i, x + t • e⟫ ≤ b i := hxt i
        rw [inner_add_right, real_inner_smul_right] at hti
        exact (le_div_iff₀ hpos).mpr (by linarith)
      have hmul : tstar * ⟪a i, e⟫ ≤ b i - ⟪a i, x⟫ := (le_div_iff₀ hpos).mp hub
      linarith
    · have hmul : tstar * ⟪a i, e⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos htstar_pos.le hnonpos
      linarith [hx_ext.1 i]
  have hx'_J₀ : x' ∈ faceOf a b J₀ := by
    refine ⟨hx'_P, ?_⟩
    intro j hj
    dsimp [x']
    rw [inner_add_right, real_inner_smul_right, hx_J₀.2 j hj, he_J₀ j hj]
    ring
  have hx'_ne : x' ≠ x := by
    intro h_eq
    have h0 : tstar • e = 0 := by
      have : (x + tstar • e) - x = 0 := by change x' - x = 0; rw [h_eq, sub_self]
      simpa using this
    rcases smul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact he_ne h2
  have hseg_eq : faceOf a b J₀ = segment ℝ x x' := by
    apply Set.Subset.antisymm
    · have he_dir : e ∈ (affineSpan ℝ (faceOf a b J₀)).direction := by
        rw [direction_affineSpan]
        have hmem := vsub_mem_vectorSpan ℝ hx'_J₀ hx_J₀
        have hdiff : x' -ᵥ x = tstar • e := by dsimp [x']; module
        rw [hdiff] at hmem
        have hsm := Submodule.smul_mem (vectorSpan ℝ (faceOf a b J₀)) tstar⁻¹ hmem
        rwa [inv_smul_smul₀ (ne_of_gt htstar_pos)] at hsm
      have hsub_span : (ℝ ∙ e) ≤ (affineSpan ℝ (faceOf a b J₀)).direction := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact he_dir
      have hdir_eq : (ℝ ∙ e) = (affineSpan ℝ (faceOf a b J₀)).direction :=
        Submodule.eq_of_le_of_finrank_eq hsub_span
          ((finrank_span_singleton_eq_one he_ne).trans hdim_J₀.symm)
      intro z hz
      have hz_dir : z - x ∈ (ℝ ∙ e) := by
        rw [hdir_eq, direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hz hx_J₀
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hz_dir
      have hz_eq : z = x + s • e := by
        calc z = x + (z - x) := by module
          _ = x + s • e := by rw [hs]
      have hs0 : 0 ≤ s := by
        have hzi₀ : ⟪a i₀, z⟫ ≤ b i₀ := hz.1 i₀
        rw [hz_eq, inner_add_right, real_inner_smul_right,
          mem_tightFinset.mp hi₀, he_i₀] at hzi₀
        linarith
      have hst : s ≤ tstar := le_csSup hbdd ⟨hs0, hz_eq ▸ hz.1⟩
      refine ⟨1 - s / tstar, s / tstar,
        sub_nonneg.mpr ((div_le_one htstar_pos).mpr hst),
        div_nonneg hs0 htstar_pos.le, by ring, ?_⟩
      dsimp [x']
      rw [hz_eq, smul_add, smul_smul, ← add_assoc, ← add_smul]
      have hc1 : (1 - s / tstar) + s / tstar = (1 : ℝ) := by ring
      have hc2 : (s / tstar) * tstar = s := div_mul_cancel₀ s (ne_of_gt htstar_pos)
      rw [hc1, hc2, one_smul]
    · exact (faceOf_convex a b J₀).segment_subset hx_J₀ hx'_J₀
  have hadj : Hirsch.Adj (Hirsch.Hpoly a b) x x' :=
    ⟨hx'_ne.symm, hseg_eq ▸ isExtreme_faceOf a b J₀⟩
  have hx'_ext : x' ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) :=
    adj_right_mem_extremePoints hadj
  have hi₀_nx' : i₀ ∉ tightFinset a b x' := by
    rw [mem_tightFinset]
    dsimp [x']
    rw [inner_add_right, real_inner_smul_right, mem_tightFinset.mp hi₀, he_i₀]
    linarith
  have hsdiff_sub : tightFinset a b x \ {i₀} ⊆ tightFinset a b x' := by
    rw [Finset.sdiff_singleton_eq_erase]
    intro j hj
    exact mem_tightFinset.mpr (hx'_J₀.2 j hj)
  exact ⟨x', hx'_ext, hx'_ne,
    ⟨⟨x, left_mem_segment ℝ x x'⟩, J₀, hseg_eq.symm⟩,
    hseg_eq ▸ hdim_J₀, hsdiff_sub, hi₀_nx',hseg_eq⟩

end FiveBridgeFacts

open scoped RealInnerProductSpace
open Hirsch KleeWalkup67.FiveStep FivePerturbFacts FiveBridgeFacts
namespace KWIncidenceBridge

theorem simple_bound (a : Fin 10 → EuclideanSpace ℝ (Fin 5)) (b : Fin 10 → ℝ)
    (hB : Bornology.IsBounded (Hpoly a b)) (hS : IsSimple a b) : DiamLE (Hpoly a b) 5 := by
  classical
  let P := Hpoly a b
  let T := tightFinset a b
  let F := Finset.univ.filter (fun s : Finset (Fin 10) => ∃ x ∈ P.extremePoints ℝ, T x = s)
  have memF {s : Finset (Fin 10)} : s ∈ F ↔ ∃ x ∈ P.extremePoints ℝ, T x = s := by simp [F]
  have hcard : ∀ s ∈ F, s.card = 5 := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := memF.mp hs
    exact (card_tightFinset_eq_ncard a b x).trans (hS.2 x hx)
  have unique {x y : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ P.extremePoints ℝ) (h : T x = T y) :
      x = y := by
    apply sub_eq_zero.mp
    apply Hirsch.vertex_tight_rows_span 5 10 a b x hx
    intro i hi
    have hix : i ∈ T x := mem_tightFinset.mpr hi
    have hiy := mem_tightFinset.mp (h ▸ hix : i ∈ T y)
    simp [inner_sub_right,hi,hiy]
  have pair : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Finset (Fin 10), t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t := by
    intro s hs i hi
    obtain ⟨x,hx,rfl⟩ := memF.mp hs
    obtain ⟨y,hy,hyx,-,-,hsub,hno,hseg⟩ :=
      exists_bounded_edge_from_simple_vertex (by decide) a b hB hx (hS.2 x hx) hi
    refine ⟨T y,⟨memF.mpr ⟨y,hy,rfl⟩,fun e => hyx (unique hy e),?_⟩,?_⟩
    · simpa [T,Finset.sdiff_singleton_eq_erase] using hsub
    · rintro t ⟨ht,hne,ht'⟩
      obtain ⟨z,hz,rfl⟩ := memF.mp ht
      have hzF : z ∈ faceOf a b ((T x).erase i) := ⟨hz.1,fun j hj => mem_tightFinset.mp (ht' hj)⟩
      have hzseg : z ∈ segment ℝ x y := hseg ▸ hzF
      have hends := (mem_extremePoints_iff_forall_segment.mp hz).2 x hx.1 y hy.1 hzseg
      rcases hends with e | e
      · exact (hne (congrArg T (by first | exact e | exact e.symm))).elim
      · exact congrArg T (by first | exact e | exact e.symm)
  have links : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : ℕ) (w : ℕ → Finset (Fin 10)),
      w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
      ∀ k < L, (w k \ w (k+1)).card ≤ 1 := by
    intro s hs t ht
    obtain ⟨x,hx,rfl⟩ := memF.mp hs
    obtain ⟨y,hy,rfl⟩ := memF.mp ht
    obtain ⟨L,w,hxw,hyw,hw,hface⟩ := Hirsch.face_connected 5 10 a b hB x y hx hy
    have hvertices : ∀ k ≤ L, w k ∈ P.extremePoints ℝ := by
      intro k hk
      induction k with
      | zero => simpa [hxw] using hx
      | succ k ih =>
        rcases hw k (by omega) with e | ha
        · exact e ▸ ih (by omega)
        · exact adj_right_mem_extremePoints ha
    refine ⟨L,T ∘ w,congrArg T hxw,congrArg T hyw,?_,?_⟩
    · intro k hk
      refine ⟨memF.mpr ⟨w k,hvertices k hk,rfl⟩,?_⟩
      intro i hi
      exact mem_tightFinset.mpr (hface k hk i (mem_tightFinset.mp (Finset.mem_inter.mp hi).1)
        (mem_tightFinset.mp (Finset.mem_inter.mp hi).2))
    · intro k hk
      change (T (w k) \ T (w (k+1))).card ≤ 1
      rcases hw k hk with e | ha
      · simp [e]
      · have h1 := adj_inter_tightFinset_card (by decide) a b (hvertices k hk.le)
          (hvertices (k+1) hk) (hS.2 _ (hvertices k hk.le)) ha
        have h2 := Finset.card_sdiff_add_card_inter (T (w k)) (T (w (k+1)))
        have h3 := hcard (T (w k)) (memF.mpr ⟨w k,hvertices k hk.le,rfl⟩)
        change ((T (w k)) ∩ (T (w (k+1)))).card = 5-1 at h1
        omega
  intro x hx y hy
  obtain ⟨w,hxw,hyw,hw,hstep⟩ := five_step_incidence_bound F hcard pair links
    (T x) (memF.mpr ⟨x,hx,rfl⟩) (T y) (memF.mpr ⟨y,hy,rfl⟩)
  let v : ℕ → EuclideanSpace ℝ (Fin 5) := fun k =>
    if h : k ≤ 5 then (memF.mp (hw k h)).choose else y
  have spec : ∀ k (h : k ≤ 5), v k ∈ P.extremePoints ℝ ∧ T (v k) = w k := by
    intro k h; simpa [v,h] using (memF.mp (hw k h)).choose_spec
  refine ⟨v,unique (spec 0 (by decide)).1 ((spec 0 (by decide)).2.trans hxw),
    unique (spec 5 le_rfl).1 ((spec 5 le_rfl).2.trans hyw),?_⟩
  intro k hk
  have hk' := spec k hk.le
  have hk1 := spec (k+1) hk
  have hI : 5 - 1 ≤ (T (v k) ∩ T (v (k+1))).card := by
    rw [hk'.2,hk1.2]
    have h1 := hcard (w k) (hw k hk.le)
    have h2 := Finset.card_sdiff_add_card_inter (w k) (w (k+1))
    have h3 := hstep k hk
    omega
  obtain ⟨p,h0,h1,hp⟩ := reach_one_of_inter_card_ge (by decide) a b hk'.1 hk1.1 (hS.2 _ hk'.1) hI
  simpa [h0,h1] using hp 0 (by decide)

end KWIncidenceBridge

open KleeWalkup67.FiveStep

theorem solution (a : Fin 10 → EuclideanSpace ℝ (Fin 5)) (b : Fin 10 → ℝ)
    (hF : IsFacetPresentation a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b)) :
    Hirsch.DiamLE (Hirsch.Hpoly a b) 5 := by
  intro u hu v hv
  obtain ⟨b',-,hB',hS',x,hx,y,hy,hproject⟩ :=
    parallel_simple_lift (by decide) a b hF hB u v hu hv
  exact hproject 5 (KWIncidenceBridge.simple_bound a b' hB' hS' x hx y hy)
