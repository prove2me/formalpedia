-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.two_set_embed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:23.944871+00:00
-- url     : https://prove2.me/submissions/e91c533e-0d9c-45b4-98ad-f4f9c456f058

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_25.hex_8e.Def_BourgainUnion_Euclidean_AveragingModel
import Theorems.hex_f3.hex_bc.Thm_BourgainUnion_Euclidean_Route_one_set_extension
import Theorems.hex_31.hex_1b.Thm_BourgainUnion_Euclidean_Route_extension_compactness
import Theorems.hex_3a.hex_39.Thm_BourgainUnion_Euclidean_Route_direct_sum_bound

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

/-- One isometry prescribed on `P` extends to the whole space, with factor `t` inside the Euclidean
complement `Q` and `s` across. -/
lemma td_ext {X : Type*} [MetricSpace X] (P Q : Set X) (hPQ : Disjoint P Q)
    (hcov : P ∪ Q = Set.univ) (hP : P.Nonempty) (hQ : IsEuclidean Q) (f : X → H2)
    (hf : ∀ x ∈ P, ∀ y ∈ P, dist (f x) (f y) = dist x y)
    (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hs2 : 2 ≤ s ^ 2)
    (hts : Real.pi / 2 ≤ (t ^ 2 - 1) * (s ^ 2 - 2)) :
    ∃ F : X → H2, Set.EqOn F f P ∧ LipOn t F Q ∧
      ∀ a ∈ P, ∀ b ∈ Q, dist (F a) (F b) ≤ s * dist a b := by
  classical
  have hmem : ∀ x, x ∈ P ∨ x ∈ Q := by
    intro x
    have : x ∈ P ∪ Q := by rw [hcov]; exact Set.mem_univ _
    exact this
  have hnot : ∀ x, x ∈ P → x ∉ Q := fun x hx hq => Set.disjoint_left.1 hPQ hx hq
  let c : X → X → ℝ := fun x y =>
    if x ∈ Q ∧ y ∈ Q then t * dist x y
    else if x ∈ P ∧ y ∈ Q then s * dist x y
    else if x ∈ Q ∧ y ∈ P then s * dist x y
    else dist (f x) (f y)
  obtain ⟨a0, ha0⟩ := hP
  have hfin : ∀ S : Finset X, ∃ F : X → H2, Set.EqOn F f (P ∩ ↑S) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ c x y := by
    intro S
    set S' : Finset X := insert a0 S
    let Q' : Set {x // x ∈ S'} := {z | (z : X) ∈ Q}
    have hQ' : IsEuclidean Q' := by
      obtain ⟨g, hg⟩ := hQ
      refine ⟨fun z => g ⟨((z : {x // x ∈ S'}) : X), z.2⟩, Isometry.of_dist_eq (fun z z' => ?_)⟩
      rw [hg.dist_eq]; rfl
    have hne : (Set.univ \ Q').Nonempty :=
      ⟨⟨a0, Finset.mem_insert_self _ _⟩, Set.mem_univ _, hnot a0 ha0⟩
    have hf' : LipOn 1 (fun z : {x // x ∈ S'} => f z) (Set.univ \ Q') := by
      intro z hz z' hz'
      have h1 : (z : X) ∈ P := (hmem z).resolve_right hz.2
      have h2 : (z' : X) ∈ P := (hmem z').resolve_right hz'.2
      rw [one_mul, hf _ h1 _ h2]; rfl
    obtain ⟨F', hF'eq, hF'lip, hF'cross, -⟩ :=
      Route.one_set_extension (X := {x // x ∈ S'}) t s ht hs hs2 hts Set.univ Q'
        (Set.subset_univ _) hQ' hne _ hf'
    refine ⟨fun x => if h : x ∈ S' then F' ⟨x, h⟩ else 0, ?_, ?_⟩
    · intro x hx
      have hxS : x ∈ S' := Finset.mem_insert_of_mem hx.2
      simp only [dif_pos hxS]
      exact hF'eq (show (⟨x, hxS⟩ : {x // x ∈ S'}) ∈ Set.univ \ Q' from
        ⟨Set.mem_univ _, hnot x hx.1⟩)
    · intro x hx y hy
      have hxS : x ∈ S' := Finset.mem_insert_of_mem hx
      have hyS : y ∈ S' := Finset.mem_insert_of_mem hy
      simp only [dif_pos hxS, dif_pos hyS, c]
      split_ifs with h1 h2 h3
      · exact hF'lip ⟨x, hxS⟩ h1.1 ⟨y, hyS⟩ h1.2
      · exact hF'cross ⟨x, hxS⟩ ⟨Set.mem_univ _, hnot x h2.1⟩ ⟨y, hyS⟩ h2.2
      · rw [dist_comm, dist_comm x y]
        exact hF'cross ⟨y, hyS⟩ ⟨Set.mem_univ _, hnot y h3.2⟩ ⟨x, hxS⟩ h3.1
      · have hxP : x ∈ P := by
          rcases hmem x with h | h
          · exact h
          · rcases hmem y with h' | h'
            · exact absurd ⟨h, h'⟩ h3
            · exact absurd ⟨h, h'⟩ h1
        have hyP : y ∈ P := by
          rcases hmem y with h | h
          · exact h
          · exact absurd ⟨hxP, h⟩ h2
        have e1 := hF'eq (show (⟨x, hxS⟩ : {x // x ∈ S'}) ∈ Set.univ \ Q' from
          ⟨Set.mem_univ _, hnot x hxP⟩)
        have e2 := hF'eq (show (⟨y, hyS⟩ : {x // x ∈ S'}) ∈ Set.univ \ Q' from
          ⟨Set.mem_univ _, hnot y hyP⟩)
        rw [e1, e2]
  obtain ⟨F, hFeq, hFc⟩ := Route.extension_compactness P ⟨a0, ha0⟩ f c hfin
  refine ⟨F, hFeq, ?_, ?_⟩
  · intro x hx y hy
    have := hFc x y
    simp only [c, if_pos (And.intro hx hy)] at this
    exact this
  · intro a ha b hb
    have := hFc a b
    simp only [c, if_neg (fun h : a ∈ Q ∧ b ∈ Q => hnot a ha h.1),
      if_pos (And.intro ha hb)] at this
    exact this

/-- A space covered by one Euclidean set embeds with distortion one. -/
lemma td_one {X : Type*} [MetricSpace X] (V : Set X) (hV : IsEuclidean V)
    (hall : ∀ x, x ∈ V) : Embeds (X := X) 1 := by
  obtain ⟨g, hg⟩ := hV
  refine ⟨fun x => g ⟨x, hall x⟩, le_refl _, fun x y => ?_⟩
  have : dist (g ⟨x, hall x⟩) (g ⟨y, hall y⟩) = dist x y := by rw [hg.dist_eq]; rfl
  rw [this, one_mul]; exact ⟨le_refl _, le_refl _⟩

theorem solution (X : Type*) [MetricSpace X] (U : Fin 2 → Set X) (hcover : Covers U)
    (hE : ∀ i, IsEuclidean (U i)) :
    ∃ D : ℝ, D < (3997/1000 : ℝ) ∧ Embeds (X := X) D := by
  classical
  set A : Set X := U 0
  set B : Set X := U 1 \ U 0
  have hmem : ∀ x, x ∈ A ∨ x ∈ B := by
    intro x
    by_cases h : x ∈ U 0
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := hcover x
      fin_cases i
      · exact absurd hi h
      · exact Or.inr ⟨hi, h⟩
  have hAB : Disjoint A B := Set.disjoint_left.2 (fun x hA hB => hB.2 hA)
  have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun x => hmem x)
  have hEA : IsEuclidean A := hE 0
  have hEB : IsEuclidean B := by
    obtain ⟨g, hg⟩ := hE 1
    refine ⟨fun z => g ⟨z.1, z.2.1⟩, Isometry.of_dist_eq (fun z z' => ?_)⟩
    rw [hg.dist_eq]; rfl
  by_cases hA : A.Nonempty
  swap
  · refine ⟨1, by norm_num, td_one B hEB (fun x => (hmem x).resolve_left
      (fun h => hA ⟨x, h⟩))⟩
  by_cases hB : B.Nonempty
  swap
  · refine ⟨1, by norm_num, td_one A hEA (fun x => (hmem x).resolve_right
      (fun h => hB ⟨x, h⟩))⟩
  -- isometries on both parts, as total maps
  obtain ⟨gA, hgA⟩ := hEA
  obtain ⟨gB, hgB⟩ := hEB
  let fA : X → H2 := fun x => if h : x ∈ A then gA ⟨x, h⟩ else 0
  let fB : X → H2 := fun x => if h : x ∈ B then gB ⟨x, h⟩ else 0
  have hisoA : ∀ x ∈ A, ∀ y ∈ A, dist (fA x) (fA y) = dist x y := by
    intro x hx y hy
    simp only [fA, dif_pos hx, dif_pos hy]
    rw [hgA.dist_eq]; rfl
  have hisoB : ∀ x ∈ B, ∀ y ∈ B, dist (fB x) (fB y) = dist x y := by
    intro x hx y hy
    simp only [fB, dif_pos hx, dif_pos hy]
    rw [hgB.dist_eq]; rfl
  -- constants
  set s : ℝ := 187/125 with hs_def
  set v : ℝ := 413/100 with hv_def
  set t : ℝ := Real.sqrt (2 * s ^ 2 + v - 1) with ht_def
  have ht2 : t ^ 2 = 2 * s ^ 2 + v - 1 := Real.sq_sqrt (by norm_num [hs_def, hv_def])
  have ht : 1 ≤ t := by
    rw [ht_def, show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num [hs_def, hv_def])
  have hs : (1:ℝ) ≤ s := by norm_num [hs_def]
  have hs2 : (2:ℝ) ≤ s ^ 2 := by norm_num [hs_def]
  have hts : Real.pi / 2 ≤ (t ^ 2 - 1) * (s ^ 2 - 2) := by
    rw [ht2]
    have := Real.pi_lt_d4
    norm_num [hs_def, hv_def]
    linarith
  have hv : (0:ℝ) < v := by norm_num [hv_def]
  have hvcap : v ≤ (s + 1) ^ 2 := by norm_num [hs_def, hv_def]
  obtain ⟨FA, hFAeq, hFAlip, hFAcross⟩ :=
    td_ext A B hAB hcov hA ⟨gB, hgB⟩ fA hisoA t s ht hs hs2 hts
  have hBA : Disjoint B A := hAB.symm
  have hcov' : B ∪ A = Set.univ := by rw [Set.union_comm]; exact hcov
  obtain ⟨FB, hFBeq, hFBlip, hFBcross⟩ :=
    td_ext B A hBA hcov' hB ⟨gA, hgA⟩ fB hisoB t s ht hs hs2 hts
  have hemb := Route.direct_sum_bound A B hAB hcov hA hB fA fB FA FB hisoA hisoB hFAeq hFBeq
    t s v ht hs hv hvcap hFAlip hFBlip hFAcross
    (fun a ha b hb => by rw [dist_comm, dist_comm a b]; exact hFBcross b hb a ha)
  refine ⟨_, ?_, hemb⟩
  have hmax : max (1 + t ^ 2 + v) (2 * s ^ 2 + 2 * v) = 2 * s ^ 2 + 2 * v := by
    rw [ht2]; apply max_eq_right; linarith
  rw [hmax, Real.sqrt_lt' (by norm_num)]
  norm_num [hs_def, hv_def]
