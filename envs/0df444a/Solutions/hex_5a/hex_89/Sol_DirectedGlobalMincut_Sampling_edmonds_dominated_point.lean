-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.edmonds_dominated_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:55.882662+00:00
-- url     : https://prove2.me/submissions/3f7e22aa-4ffd-467b-9795-de50643cef6e

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
import Theorems.hex_46.hex_e5.Thm_BasicPackArb_Main_theorem_1_6

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EDM

variable {n m : ℕ}

def multi (G : Graph n m) (w : Fin m → ℕ) : Digraph (Fin n) (Σ e : Fin m, Fin (w e)) :=
  ⟨fun a => G.tail a.1, fun a => G.head a.1, Finset.univ.filter (fun a => a.1 ∈ G.arcs)⟩

lemma multi_inDeg (G : Graph n m) (w : Fin m → ℕ) (X : Finset (Fin n)) :
    (multi G w).inDeg X = ∑ e ∈ G.enteringArcs X, w e := by
  unfold Digraph.inDeg
  have : (multi G w).enteringArcs X =
      (G.enteringArcs X).sigma (fun _ => Finset.univ) := by
    ext a
    unfold Digraph.enteringArcs
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
    unfold multi
    dsimp only
    rw [Finset.mem_filter]
    simp
  rw [this, Finset.card_sigma]
  simp

theorem packing (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ e, (Finset.univ.filter (fun s => e ∈ A s)).card ≤ w e := by
  set D := multi G w with hD
  set M : Matroid (Fin k) := Matroid.freeOn Set.univ with hM
  have hind : MIndependent (fun _ : Fin k => r) M := by
    intro v; rw [hM, Matroid.freeOn_indep_iff]; exact Set.subset_univ _
  have hconn : MConnected D (fun _ : Fin k => r) M := by
    intro X hX
    rw [hM, Matroid.eRk_freeOn (Set.subset_univ _), Matroid.eRk_freeOn (Set.subset_univ _)]
    by_cases hr : r ∈ X
    · have : (fun _ : Fin k => r) ⁻¹' (X : Set (Fin n)) = Set.univ := by
        ext s; simp [hr]
      rw [this]; exact le_add_self
    · have : (fun _ : Fin k => r) ⁻¹' (X : Set (Fin n)) = ∅ := by
        ext s; simp [hr]
      rw [this, Set.encard_empty, add_zero, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, hD, multi_inDeg]
      exact_mod_cast hcut X ⟨hX, hr⟩
  obtain ⟨T, hroot, hdisj, hbase⟩ :=
    (theorem_1_6 D (fun _ : Fin k => r) M (by rw [hM]; rfl)).2 ⟨hind, hconn⟩
  have hverts : ∀ s v, v ∈ (T s).verts := by
    intro s v
    have := hbase v
    rw [hM, Matroid.freeOn_isBase_iff] at this
    have hs : s ∈ {s | v ∈ (T s).verts} := by rw [this]; exact Set.mem_univ _
    exact hs
  refine ⟨fun s => (T s).arcs.image Sigma.fst, ?_, ?_⟩
  · intro s
    have hr : (T s).root = r := hroot s
    refine ⟨⟨Finset.univ, (T s).arcs.image Sigma.fst, r, ?_,
      fun _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _, Finset.mem_univ _,
      ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · intro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      have := (T s).arcs_subset ha
      rw [hD] at this
      simp only [multi, Finset.mem_filter] at this
      exact this.2
    · intro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      have := (T s).root_inDeg a ha
      rw [hr] at this
      exact this
    · intro v _ hv
      obtain ⟨a, ⟨ha, hah⟩, hu⟩ := (T s).inDeg_one v (hverts s v) (by rw [hr]; exact hv)
      refine ⟨a.1, ⟨Finset.mem_image.2 ⟨a, ha, rfl⟩, hah⟩, ?_⟩
      rintro e ⟨he, heh⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
      rw [hu b ⟨hb, heh⟩]
    · intro v hv
      clear hv
      have h := (T s).reach v (hverts s v)
      rw [hr] at h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        obtain ⟨a, ha, h1, h2⟩ := hyz
        exact Relation.ReflTransGen.tail ih ⟨a.1, Finset.mem_image.2 ⟨a, ha, rfl⟩, h1, h2⟩
  · intro e
    have key : ∀ s ∈ Finset.univ.filter (fun s => e ∈ (T s).arcs.image Sigma.fst),
        ∃ i : Fin (w e), (⟨e, i⟩ : Σ e : Fin m, Fin (w e)) ∈ (T s).arcs := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_image] at hs
      obtain ⟨⟨e', i⟩, ha, he'⟩ := hs.2
      simp only at he'
      subst he'
      exact ⟨i, ha⟩
    have hcopies : (Finset.univ.filter (fun a : Σ e : Fin m, Fin (w e) => a.1 = e)).card = w e := by
      have : Finset.univ.filter (fun a : Σ e : Fin m, Fin (w e) => a.1 = e) =
          (Finset.univ : Finset (Fin (w e))).map ⟨fun i => ⟨e, i⟩, fun i j h => by simpa using h⟩ := by
        ext ⟨e', i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro rfl; exact ⟨i, rfl⟩
        · rintro ⟨j, hj⟩; cases hj; rfl
      rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hdisj' : (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
        (fun s => (T s).arcs.filter (fun a => a.1 = e))) := by
      intro s1 _ s2 _ hne
      exact Finset.disjoint_filter_filter (hdisj s1 s2 hne)
    calc (Finset.univ.filter (fun s => e ∈ (T s).arcs.image Sigma.fst)).card
        = ∑ s ∈ Finset.univ.filter (fun s => e ∈ (T s).arcs.image Sigma.fst), 1 := by simp
      _ ≤ ∑ s ∈ Finset.univ.filter (fun s => e ∈ (T s).arcs.image Sigma.fst),
            ((T s).arcs.filter (fun a => a.1 = e)).card := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨i, hi⟩ := key s hs
          exact Finset.card_pos.2 ⟨⟨e, i⟩, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
      _ ≤ ∑ s, ((T s).arcs.filter (fun a => a.1 = e)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (Finset.univ.biUnion (fun s => (T s).arcs.filter (fun a => a.1 = e))).card :=
          (Finset.card_biUnion hdisj').symm
      _ ≤ (Finset.univ.filter (fun a : Σ e : Fin m, Fin (w e) => a.1 = e)).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_biUnion, Finset.mem_filter] at ha
          obtain ⟨_, _, _, h⟩ := ha
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      _ = w e := hcopies

theorem dominated (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ x ∈ arborescencePolytope G r, ∀ e, x e ≤ (w e : ℝ) / k := by
  obtain ⟨A, hA, hmult⟩ := packing G r w k hcut
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨∑ s, (1 / (k : ℝ)) • incidence (A s), ?_, ?_⟩
  · unfold arborescencePolytope
    apply (convex_convexHull ℝ _).sum_mem
    · intro s _; positivity
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · intro s _
      exact subset_convexHull ℝ _ ⟨A s, hA s, rfl⟩
  · intro e
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, incidence]
    rw [← Finset.mul_sum, Finset.sum_boole]
    rw [one_div, ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ hk'.le
    exact_mod_cast hmult e

end EDM

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ x ∈ arborescencePolytope G r, ∀ e, x e ≤ (w e : ℝ) / k :=
  EDM.dominated G r w k hk hcut
