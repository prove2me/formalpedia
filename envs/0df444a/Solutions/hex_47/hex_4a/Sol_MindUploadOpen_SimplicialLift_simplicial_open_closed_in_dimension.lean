-- Prove2me | solution 1 for MindUploadOpen.SimplicialLift.simplicial_open_closed_in_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:05:13.586314+00:00
-- url     : https://prove2.me/submissions/c708d365-2ba3-45f0-a211-0717596739e1

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift

namespace SOC

def thick {d : ℕ} (ε : ℝ) (H : Set (Space d)) : Set (Space d) :=
  {y | ∃ z ∈ H, ∀ k, |y k - z k| < ε}

theorem thick_open {d : ℕ} (ε : ℝ) (H : Set (Space d)) : IsOpen (thick ε H) := by
  have : thick ε H = ⋃ z ∈ H, Set.univ.pi (fun k => Set.Ioo (z k - ε) (z k + ε)) := by
    ext y
    simp only [thick, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_univ_pi, Set.mem_Ioo,
      exists_prop]
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨z, hz, fun k => ?_⟩
      have := abs_lt.mp (h k)
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨z, hz, h⟩
      refine ⟨z, hz, fun k => abs_lt.mpr ?_⟩
      constructor <;> linarith [(h k).1, (h k).2]
  rw [this]
  exact isOpen_biUnion (fun z _ => isOpen_set_pi Set.finite_univ (fun k _ => isOpen_Ioo))

theorem thick_convex {d : ℕ} (ε : ℝ) (H : Set (Space d)) (hH : Convex ℝ H) :
    Convex ℝ (thick ε H) := by
  rintro y1 ⟨z1, hz1, h1⟩ y2 ⟨z2, hz2, h2⟩ a b ha hb hab
  refine ⟨a • z1 + b • z2, hH hz1 hz2 ha hb hab, fun k => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : a * y1 k + b * y2 k - (a * z1 k + b * z2 k) =
      a * (y1 k - z1 k) + b * (y2 k - z2 k) := by ring
  rw [e]
  have hu := h1 k
  have hv := h2 k
  have hle : |a * (y1 k - z1 k) + b * (y2 k - z2 k)| ≤
      a * |y1 k - z1 k| + b * |y2 k - z2 k| := by
    calc _ ≤ |a * (y1 k - z1 k)| + |b * (y2 k - z2 k)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  by_cases ha0 : a = 0
  · subst ha0
    have : b = 1 := by linarith
    subst this
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h3 : a * |y1 k - z1 k| < a * ε := mul_lt_mul_of_pos_left hu hapos
    have h4 : b * |y2 k - z2 k| ≤ b * ε := mul_le_mul_of_nonneg_left hv.le hb
    have : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    linarith

theorem thick_mono {d : ℕ} {a b : ℝ} (hab : a ≤ b) (H : Set (Space d)) :
    thick a H ⊆ thick b H := by
  rintro y ⟨z, hz, h⟩
  exact ⟨z, hz, fun k => lt_of_lt_of_le (h k) hab⟩

theorem self_thick {d : ℕ} {ε : ℝ} (hε : 0 < ε) (H : Set (Space d)) : H ⊆ thick ε H := by
  intro y hy
  exact ⟨y, hy, fun k => by simpa using hε⟩

theorem sep {ι : Type*} [Fintype ι] (i0 : ι) {d : ℕ} (A : ι → Set (Space d))
    (hA : ∀ j, IsCompact (A j)) (hempty : ¬ ∃ z, ∀ j, z ∈ A j) :
    ∃ ε > 0, ¬ ∃ y : Space d, ∀ j, ∃ z ∈ A j, ∀ k, |y k - z k| < ε := by
  by_cases hne : ∀ j, (A j).Nonempty
  swap
  · simp only [not_forall, Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨j, hj⟩ := hne
    refine ⟨1, one_pos, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := hy j
    rw [hj] at hz
    exact hz
  let K : Set (ι → Space d) := Set.univ.pi A
  have hK : IsCompact K := isCompact_univ_pi hA
  have hKne : K.Nonempty := Set.univ_pi_nonempty_iff.mpr hne
  let g : (ι → Space d) → ℝ := fun w => ∑ j, ∑ k, |w j k - w i0 k|
  have hg : Continuous g := by
    apply continuous_finset_sum
    intro j _
    apply continuous_finset_sum
    intro k _
    have c1 : Continuous fun w : ι → Space d => w j k :=
      (continuous_apply k).comp (continuous_apply j)
    have c2 : Continuous fun w : ι → Space d => w i0 k :=
      (continuous_apply k).comp (continuous_apply i0)
    exact (c1.sub c2).abs
  obtain ⟨w0, hw0, hmin⟩ := hK.exists_isMinOn hKne hg.continuousOn
  have hnn : ∀ w, 0 ≤ g w := fun w =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hpos : 0 < g w0 := by
    by_contra hle
    have h0 : g w0 = 0 := le_antisymm (not_lt.mp hle) (hnn w0)
    apply hempty
    refine ⟨w0 i0, fun j => ?_⟩
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _)).mp h0 j (Finset.mem_univ j)
    have hjk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg _)).mp hj
    have : w0 j = w0 i0 :=
      funext fun k => sub_eq_zero.mp (abs_eq_zero.mp (hjk k (Finset.mem_univ k)))
    rw [← this]
    exact hw0 j (Set.mem_univ j)
  set m := g w0 with hm
  set ε : ℝ := m / (2 * ((Fintype.card ι : ℝ) * d) + 2) with hεdef
  have hden : 0 < 2 * ((Fintype.card ι : ℝ) * d) + 2 := by positivity
  have hε : 0 < ε := div_pos hpos hden
  refine ⟨ε, hε, ?_⟩
  rintro ⟨y, hy⟩
  choose z hz hzy using hy
  have hzK : z ∈ K := fun j _ => hz j
  have hle : m ≤ g z := hmin hzK
  have hbound : g z ≤ ∑ j : ι, ∑ k : Fin d, 2 * ε := by
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    have h1 := hzy j k
    have h2 := hzy i0 k
    calc |z j k - z i0 k| = |(y k - z i0 k) - (y k - z j k)| := by ring_nf
      _ ≤ |y k - z i0 k| + |y k - z j k| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have e1 : (Fintype.card ι : ℝ) * ((d : ℝ) * (2 * ε)) =
      (2 * ((Fintype.card ι : ℝ) * d) + 2) * ε - 2 * ε := by ring
  have e2 : (2 * ((Fintype.card ι : ℝ) * d) + 2) * ε = m := by
    rw [hεdef, mul_div_cancel₀ _ hden.ne']
  linarith

theorem common_eps {K : Type*} [Fintype K] [Nonempty K] (P : K → ℝ → Prop)
    (hmono : ∀ k a b, 0 < a → a ≤ b → P k b → P k a) (h : ∀ k, ∃ ε > 0, P k ε) :
    ∃ ε > 0, ∀ k, P k ε := by
  choose e he hP using h
  have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty e :=
    (Finset.lt_inf'_iff _).mpr (fun k _ => he k)
  exact ⟨_, hpos, fun k =>
    hmono k _ _ hpos (Finset.inf'_le _ (Finset.mem_univ k)) (hP k)⟩

end SOC

theorem solution
    (n d : ℕ) (hn : 1 ≤ n) (C : Code n) (hC : ∅ ∈ C)
    (hcomplex : IsSimplicial C) :
    OpenConvexIn n d C ↔ ClosedConvexIn n d C := by
  classical
  have hpat : ∀ {U : Fin n → Set (Space d)}, codeOf U = C → ∀ y : Space d,
      (Finset.univ.filter (fun i => y ∈ U i)) ∈ C := by
    intro U hU y
    rw [← hU]
    exact ⟨y, fun i => by simp⟩
  have hwit : ∀ {U : Fin n → Set (Space d)}, codeOf U = C → ∃ x : Finset (Fin n) → Space d,
      ∀ s ∈ C, ∀ i, x s ∈ U i ↔ i ∈ s := by
    intro U hU
    have hw : ∀ s : Finset (Fin n), ∃ x : Space d, s ∈ C → ∀ i, x ∈ U i ↔ i ∈ s := by
      intro s
      by_cases hs : s ∈ C
      · rw [← hU] at hs
        obtain ⟨x, hx⟩ := hs
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose x hx using hw
    exact ⟨x, fun s hs => hx s hs⟩
  have hull : ∀ {U : Fin n → Set (Space d)}, (∀ i, Convex ℝ (U i)) → codeOf U = C →
      ∃ (x : Finset (Fin n) → Space d) (H : Fin n → Set (Space d)),
        (∀ i, IsCompact (H i) ∧ Convex ℝ (H i) ∧ H i ⊆ U i) ∧
        (∀ s ∈ C, ∀ i, x s ∈ U i ↔ i ∈ s) ∧ (∀ s ∈ C, ∀ i ∈ s, x s ∈ H i) := by
    intro U hUc hU
    obtain ⟨x, hx⟩ := hwit hU
    refine ⟨x, fun i => convexHull ℝ (x '' {s | s ∈ C ∧ i ∈ s}),
      fun i => ⟨?_, convex_convexHull ℝ _, ?_⟩, hx, ?_⟩
    · exact ((Set.toFinite _).image x).isCompact_convexHull ℝ
    · apply convexHull_min _ (hUc i)
      rintro _ ⟨s, ⟨hs, hi⟩, rfl⟩
      exact (hx s hs i).mpr hi
    · intro s hs i hi
      exact subset_convexHull ℝ _ ⟨s, ⟨hs, hi⟩, rfl⟩
  constructor
  · rintro ⟨U, hU, hcode⟩
    obtain ⟨x, H, hH, hx, hxH⟩ := hull (fun i => (hU i).2) hcode
    refine ⟨H, fun i => ⟨(hH i).1.isClosed, (hH i).2.1⟩, ?_⟩
    ext s
    constructor
    · rintro ⟨y, hy⟩
      apply hcomplex _ (hpat hcode y) s
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hH i).2.2 ((hy i).mpr hi)
    · intro hs
      refine ⟨x s, fun i => ⟨fun h => ?_, fun hi => hxH s hs i hi⟩⟩
      exact (hx s hs i).mp ((hH i).2.2 h)
  · rintro ⟨U, hU, hcode⟩
    obtain ⟨x, H, hH, hx, hxH⟩ := hull (fun i => (hU i).2) hcode
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨ε1, hε1, hP1⟩ := SOC.common_eps
      (fun (σ : Finset (Fin n)) (ε : ℝ) => σ ∉ C → ¬ ∃ y, ∀ j ∈ σ, y ∈ SOC.thick ε (H j))
      (fun σ a b _ hab h hσ hex => by
        obtain ⟨y, hy⟩ := hex
        exact h hσ ⟨y, fun j hj => SOC.thick_mono hab _ (hy j hj)⟩)
      (fun σ => by
        by_cases hσ : σ ∈ C
        · exact ⟨1, one_pos, fun h => absurd hσ h⟩
        · have hne : σ.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro rfl
            exact hσ hC
          obtain ⟨i0, hi0⟩ := hne
          obtain ⟨ε, hε, hsep⟩ := SOC.sep (ι := {j // j ∈ σ}) ⟨i0, hi0⟩ (fun j => H j.val)
            (fun j => (hH j.val).1) (by
              rintro ⟨z, hz⟩
              apply hσ
              apply hcomplex _ (hpat hcode z) σ
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hH i).2.2 (hz ⟨i, hi⟩))
          refine ⟨ε, hε, fun _ => ?_⟩
          rintro ⟨y, hy⟩
          exact hsep ⟨y, fun j => hy j.val j.property⟩)
    obtain ⟨ε2, hε2, hP2⟩ := SOC.common_eps
      (fun (p : Finset (Fin n) × Fin n) (ε : ℝ) =>
        p.1 ∈ C → p.2 ∉ p.1 → x p.1 ∉ SOC.thick ε (H p.2))
      (fun p a b _ hab h h1 h2 hmem => h h1 h2 (SOC.thick_mono hab _ hmem))
      (fun p => by
        by_cases hp : p.1 ∈ C ∧ p.2 ∉ p.1
        · obtain ⟨ε, hε, hsep⟩ := SOC.sep (ι := Bool) true
            (fun b => if b then H p.2 else {x p.1})
            (fun b => by cases b <;> simp [isCompact_singleton, (hH p.2).1])
            (by
              rintro ⟨z, hz⟩
              have h1 := hz true
              have h2 := hz false
              simp only [if_true, Bool.false_eq_true, if_false, Set.mem_singleton_iff] at h1 h2
              subst h2
              exact hp.2 ((hx p.1 hp.1 p.2).mp ((hH p.2).2.2 h1)))
          refine ⟨ε, hε, fun _ _ hmem => hsep ⟨x p.1, fun b => ?_⟩⟩
          cases b
          · exact ⟨x p.1, by simp, fun k => by simpa using hε⟩
          · simpa [SOC.thick] using hmem
        · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩)
    refine ⟨fun i => SOC.thick (min ε1 ε2) (H i),
      fun i => ⟨SOC.thick_open _ _, SOC.thick_convex _ _ (hH i).2.1⟩, ?_⟩
    ext s
    constructor
    · rintro ⟨y, hy⟩
      by_contra hs
      exact hP1 s hs ⟨y, fun j hj => SOC.thick_mono (min_le_left _ _) _ ((hy j).mpr hj)⟩
    · intro hs
      refine ⟨x s, fun i => ⟨fun h => ?_,
        fun hi => SOC.self_thick (lt_min hε1 hε2) _ (hxH s hs i hi)⟩⟩
      by_contra hi
      exact hP2 (s, i) hs hi (SOC.thick_mono (min_le_right _ _) _ h)
