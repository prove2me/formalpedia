-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.figure_1_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:51:50.636124+00:00
-- url     : https://prove2.me/submissions/ee61afd5-e531-48be-bb63-22398ce20e9e

import Mathlib
import Theorems.hex_e0.hex_a1.Thm_DirectedGlobalMincut_Sampling_claim_4_2

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace F1

def G1 : Graph 5 8 := ⟨![0, 3, 0, 3, 1, 1, 3, 1], ![1, 2, 3, 4, 2, 4, 1, 3], Finset.univ⟩

def T1 : Finset (Fin 8) := {0, 1, 2, 3}

lemma isTree_of (R : Finset (Fin 8)) (h1 : ∀ a ∈ R, G1.head a ≠ 0)
    (h2 : ∀ v : Fin 5, v ≠ 0 → ∃! a, a ∈ R ∧ G1.head a = v)
    (h3 : ∀ v : Fin 5, Relation.ReflTransGen (fun x y => ∃ a ∈ R, G1.tail a = x ∧ G1.head a = y) 0 v) :
    IsTree G1 0 R :=
  ⟨{ verts := Finset.univ, arcs := R, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := h1,
     inDeg_one := fun v _ hv => h2 v hv,
     reach := fun v _ => h3 v }, rfl, rfl, rfl⟩

lemma step {R : Finset (Fin 8)} {x y : Fin 5} (a : Fin 8) (ha : a ∈ R) (hx : G1.tail a = x)
    (hy : G1.head a = y) {z : Fin 5}
    (h : Relation.ReflTransGen (fun x y => ∃ a ∈ R, G1.tail a = x ∧ G1.head a = y) z x) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ R, G1.tail a = x ∧ G1.head a = y) z y :=
  h.tail ⟨a, ha, hx, hy⟩

lemma treeT : IsTree G1 0 T1 := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨1, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨2, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨3, by decide, fun a _ => by revert a; decide⟩
  · intro v
    have hc := step (R := T1) 2 (by decide) rfl rfl Relation.ReflTransGen.refl
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact step 0 (by decide) rfl rfl Relation.ReflTransGen.refl
    · exact step 1 (by decide) rfl rfl hc
    · exact hc
    · exact step 3 (by decide) rfl rfl hc

lemma treeA : IsTree G1 0 {0, 4, 5, 7} := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨4, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨7, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨5, by decide, fun a _ => by revert a; decide⟩
  · intro v
    have ha := step (R := {0, 4, 5, 7}) 0 (by decide) rfl rfl Relation.ReflTransGen.refl
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact ha
    · exact step 4 (by decide) rfl rfl ha
    · exact step 7 (by decide) rfl rfl ha
    · exact step 5 (by decide) rfl rfl ha

lemma treeB : IsTree G1 0 {1, 2, 3, 6} := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨6, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨1, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨2, by decide, fun a _ => by revert a; decide⟩
    · exact ⟨3, by decide, fun a _ => by revert a; decide⟩
  · intro v
    have hc := step (R := {1, 2, 3, 6}) 2 (by decide) rfl rfl Relation.ReflTransGen.refl
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact step 6 (by decide) rfl rfl hc
    · exact step 1 (by decide) rfl rfl hc
    · exact hc
    · exact step 3 (by decide) rfl rfl hc

lemma cw (S : Finset (Fin 5)) : cutWeight G1 (fun _ => 1) S = ((G1.enteringArcs S).card : ℝ) := by
  simp [cutWeight]

lemma mincut : ∀ S : Finset (Fin 5), (0 : Fin 5) ∉ S → S.Nonempty → 2 ≤ (G1.enteringArcs S).card := by
  decide

theorem main :
    ∃ (G : Graph 5 8) (T : Finset (Fin 8))
      (g : WarmNode (0 : Fin 5) T × WarmNode (0 : Fin 5) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧
      (∀ S, IsRootedCut 0 S → 2 ≤ cutWeight G (fun _ => 1) S) ∧
      (∃ S, IsRootedCut 0 S ∧ cutWeight G (fun _ => 1) S = 2) ∧
      FeasibleFlow (warmNetwork G 0 T (fun _ => 1 / 2)) g ∧
      warmProjection G 0 T g = fun _ => 1 / 2 := by
  have hx : (fun _ : Fin 8 => (1 / 2 : ℝ)) ∈ arborescencePolytope G1 0 := by
    have hmem := (convex_convexHull ℝ {x | ∃ T, IsTree G1 0 T ∧ x = incidence T})
        (subset_convexHull ℝ _ (show incidence {0, 4, 5, 7} ∈ {x | ∃ T, IsTree G1 0 T ∧ x = incidence T}
          from ⟨_, treeA, rfl⟩))
        (subset_convexHull ℝ _ (show incidence {1, 2, 3, 6} ∈ {x | ∃ T, IsTree G1 0 T ∧ x = incidence T}
          from ⟨_, treeB, rfl⟩)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
    have heq : (fun _ : Fin 8 => (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) • incidence {0, 4, 5, 7} + (1 / 2 : ℝ) • incidence {1, 2, 3, 6} := by
      funext e
      fin_cases e <;> simp [incidence] <;> norm_num
    unfold arborescencePolytope
    rw [heq]; exact hmem
  obtain ⟨g, hg, hp⟩ := claim_4_2 G1 0 T1 treeT (fun _ => 1 / 2) (fun _ => 1 / 2)
    (fun _ => by norm_num) hx (fun _ => le_refl _)
  refine ⟨G1, T1, g, rfl, treeT, ?_, ⟨{1}, ⟨by decide, by decide⟩, ?_⟩, hg, hp⟩
  · intro S hS
    rw [cw]
    exact_mod_cast mincut S hS.2 hS.1
  · rw [cw]
    have : (G1.enteringArcs {1}).card = 2 := by decide
    rw [this]; norm_num

end F1

theorem solution :
    ∃ (G : Graph 5 8) (T : Finset (Fin 8))
      (g : WarmNode (0 : Fin 5) T × WarmNode (0 : Fin 5) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧
      (∀ S, IsRootedCut 0 S → 2 ≤ cutWeight G (fun _ => 1) S) ∧
      (∃ S, IsRootedCut 0 S ∧ cutWeight G (fun _ => 1) S = 2) ∧
      FeasibleFlow (warmNetwork G 0 T (fun _ => 1 / 2)) g ∧
      warmProjection G 0 T g = fun _ => 1 / 2 := F1.main
