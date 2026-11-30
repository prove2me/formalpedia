-- Prove2me | solution 1 for AMPLowDeg.RankOne.fcum_map
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:26.473398+00:00
-- url     : https://prove2.me/submissions/6ffa34ae-3c80-4b4b-a5ea-65e243af7aec

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FB
open AMPLowDeg.RankOne

/-- Push a finpartition of `S` forward along an embedding. -/
noncomputable def mapFP {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    {S : Finset ι} (P : Finpartition S) : Finpartition (S.map e) :=
  Finpartition.ofExistsUnique (P.parts.map ⟨fun A => A.map e, Finset.map_injective e⟩)
    (by
      intro p hp
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 hp
      exact Finset.map_subset_map.2 (P.le hA))
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨A, ⟨hA, hxA⟩, huniq⟩ := P.existsUnique_mem hx
      refine ⟨A.map e, ⟨Finset.mem_map_of_mem _ hA, Finset.mem_map_of_mem _ hxA⟩, ?_⟩
      rintro t ⟨ht, hxt⟩
      obtain ⟨A', hA', rfl⟩ := Finset.mem_map.1 ht
      have hxA' : x ∈ A' := (Finset.mem_map' e).1 hxt
      have : A' = A := huniq A' ⟨hA', hxA'⟩
      subst this; rfl)
    (by
      intro h
      obtain ⟨A, hA, hA0⟩ := Finset.mem_map.1 h
      have : A = ∅ := Finset.map_eq_empty.1 hA0
      rw [this] at hA
      exact P.bot_notMem hA)

/-- Pull a finpartition of `S.map e` back along an embedding. -/
noncomputable def comapFP {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    {S : Finset ι} (Q : Finpartition (S.map e)) : Finpartition S :=
  Finpartition.ofExistsUnique (Q.parts.image (fun B => S.filter (fun x => e x ∈ B)))
    (by
      intro p hp
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.filter_subset _ _)
    (by
      intro x hx
      have hy : e x ∈ S.map e := Finset.mem_map_of_mem _ hx
      obtain ⟨B, ⟨hB, hxB⟩, huniq⟩ := Q.existsUnique_mem hy
      refine ⟨S.filter (fun x => e x ∈ B), ⟨Finset.mem_image_of_mem _ hB,
        Finset.mem_filter.2 ⟨hx, hxB⟩⟩, ?_⟩
      rintro t ⟨ht, hxt⟩
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 ht
      have : B' = B := huniq B' ⟨hB', (Finset.mem_filter.1 hxt).2⟩
      subst this; rfl)
    (by
      intro h
      obtain ⟨B, hB, hB0⟩ := Finset.mem_image.1 h
      obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hB
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Q.le hB hy)
      have : x ∈ S.filter (fun x => e x ∈ B) := Finset.mem_filter.2 ⟨hx, hy⟩
      rw [hB0] at this
      exact Finset.notMem_empty _ this)

theorem map_filter_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    {S : Finset ι} {B : Finset κ} (hB : B ⊆ S.map e) :
    (S.filter (fun x => e x ∈ B)).map e = B := by
  ext y
  simp only [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨-, hxB⟩, rfl⟩; exact hxB
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (hB hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

theorem filter_map_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    {S A : Finset ι} (hA : A ⊆ S) :
    S.filter (fun x => e x ∈ A.map e) = A := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_map' e]
  exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩

theorem fcum_map' {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    (m : Finset κ → ℝ) (S : Finset ι) :
    fcum m (S.map e) = fcum (fun A => m (A.map e)) S := by
  unfold fcum
  symm
  refine Finset.sum_bij' (fun P _ => mapFP e P) (fun Q _ => comapFP e Q)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro P _
    ext1
    simp only [mapFP, comapFP, Finpartition.ofExistsUnique_parts]
    ext A
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨B, ⟨A', hA', rfl⟩, rfl⟩
      rw [filter_map_eq e (P.le hA')]; exact hA'
    · intro hA
      exact ⟨A.map e, ⟨A, hA, rfl⟩, filter_map_eq e (P.le hA)⟩
  · intro Q _
    ext1
    simp only [mapFP, comapFP, Finpartition.ofExistsUnique_parts]
    ext B
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨A, ⟨B', hB', rfl⟩, rfl⟩
      rw [map_filter_eq e (Q.le hB')]; exact hB'
    · intro hB
      exact ⟨S.filter (fun x => e x ∈ B), ⟨B, hB, rfl⟩, map_filter_eq e (Q.le hB)⟩
  · intro P _
    simp only [mapFP, Finpartition.ofExistsUnique_parts, Finset.card_map, Finset.prod_map,
      Function.Embedding.coeFn_mk]

end AMPLD_FB

open AMPLowDeg.RankOne AMPLD_FB

theorem solution {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    (m : Finset κ → ℝ) (S : Finset ι) :
    fcum m (S.map e) = fcum (fun A => m (A.map e)) S :=
  fcum_map' e m S
