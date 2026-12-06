-- Prove2me | solution 1 for MRW20.thm_4_6_ties
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T14:50:56.56515+00:00
-- url     : https://prove2.me/submissions/e3a1bfa8-3002-4be4-b6d7-9cdf1f4e4bde

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Theorems.hex_51.hex_48.Thm_MRW20_thm_4_6

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 4.6 with ties allowed for the last tile

Theorem 4.6 of Meunier, Regnault and Woods, in the form the printed sentence states: no tile of the
path lies east of the last tile, but other tiles may share its column. The proof applies the
strict version `MRW20.thm_4_6` to the prefix of the path that ends at its first visit to the last
column, and lifts either conclusion from that prefix back to the path. The small lemmas about
prefixes of typed paths that this needs are proved here.
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

theorem TypedPath.take_subset {law : Model.InteractionLaw PortState} (P : TypedPath d law)
    (n : ℕ) (hn : 0 < n) :
    ∀ x ∈ (P.take n hn).nodes, x ∈ P.nodes :=
  fun _ hx => List.mem_of_mem_take hx

theorem TypedPath.take_last {law : Model.InteractionLaw PortState} (P : TypedPath d law)
    (n : ℕ) (hn : 0 < n) (hle : n ≤ P.nodes.length) :
    (P.take n hn).last = P.nodes[n - 1]'(by omega) := by
  unfold TypedPath.last
  rw [List.getLast_eq_getElem]
  simp [List.getElem_take, List.length_take, Nat.min_eq_left hle]

theorem TypedWord.exists_firstIndex (w : TypedWord d PortState)
    (q : Position d → Prop) [DecidablePred q] (h : ∃ n ∈ w, q n.1) :
    ∃ s, ∃ hs : s < w.length, q (w[s]).1 ∧
      ∀ k (hk : k < s), ¬ q (w[k]'(hk.trans hs)).1 := by
  have hlt : w.findIdx (fun n => decide (q n.1)) < w.length :=
    List.findIdx_lt_length_of_exists (by simpa using h)
  refine ⟨_, hlt, ?_, ?_⟩
  · simpa using List.findIdx_getElem (w := hlt)
  · intro k hk
    simpa using List.not_of_lt_findIdx hk

variable {Label : Type*} [DecidableEq Label]

theorem Anchored.take {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) (n : ℕ)
    (hn : 0 < n) : Anchored S α parent (P.take n hn) where
  parent_occupied := h.parent_occupied
  parent_step := by rw [TypedPath.take_head]; exact h.parent_step
  inventory := fun x hx => h.inventory x (P.take_subset n hn x hx)
  vacant := fun x hx => h.vacant x (P.take_subset n hn x hx)

end Paths
end ATAM

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem ProduciblePath.take {S : System d Label} {P : TypedPath d S.glue.interactionLaw}
    (hP : ProduciblePath S P) (n : ℕ) (hn : 0 < n) : ProduciblePath S (P.take n hn) := by
  obtain ⟨parent, h⟩ := hP
  exact ⟨parent, h.take n hn⟩

theorem conflict_of_subword {β : Configuration (Position d) (TileType d (GluePort Label))}
    {w w' : TypedWord d (GluePort Label)} (hsub : ∀ n ∈ w, n ∈ w') (hc : Conflict β w) :
    Conflict β w' := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  exact ⟨n, hsub n hn, t, ht, hne⟩

theorem fragilePath_of_subword (S : System d Label)
    {P Q : TypedPath d S.glue.interactionLaw} (hsub : ∀ n ∈ P.nodes, n ∈ Q.nodes)
    {β : S.State} (hβ : S.FiniteProduces S.seedState β) (hc : Conflict β.1 P.nodes) :
    Conflict β.1 Q.nodes ∧ FragilePath S Q :=
  ⟨conflict_of_subword hsub hc, β, hβ, conflict_of_subword hsub hc⟩

theorem pumpWord_take {PortState : Type*} {law : Model.InteractionLaw PortState}
    (P : TypedPath d law)
    (n : ℕ) (hn : 0 < n) (i j : ℕ) (hij : i < j) (hj : j < (P.take n hn).nodes.length) :
    (P.take n hn).pumpWord i j hij hj =
      P.pumpWord i j hij (lt_of_lt_of_le hj (by simp)) := by
  funext m
  unfold TypedPath.pumpWord TypedPath.pumpVector
  simp only [TypedPath.take_nodes, List.getElem_take]

theorem pumpable_of_prefix (S : System d Label) (P : TypedPath d S.glue.interactionLaw)
    (n : ℕ) (hn : 0 < n) (h : Pumpable S (P.take n hn)) : Pumpable S P := by
  rcases h with ⟨i, j, hij, hj, parent, Q, hQ, hanch⟩
  refine ⟨i, j, hij, lt_of_lt_of_le hj (by simp), parent, Q, ?_, hanch⟩
  rw [hQ, pumpWord_take]

theorem fragilePath_of_prefix (S : System d Label) (P : TypedPath d S.glue.interactionLaw)
    (n : ℕ) (hn : 0 < n) (h : FragilePath S (P.take n hn)) : FragilePath S P := by
  rcases h with ⟨β, hβ, hc⟩
  exact (fragilePath_of_subword S (P.take_subset n hn) hβ hc).2

end MRW20
end Tile

theorem solution.{u} {Label : Type u} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw)
    (htemperature : S.TemperatureOne) (hP : Tile.MRW20.ProduciblePath S P)
    (heast : ∀ z ∈ P.nodes, z.1 0 ≤ P.last.1 0)
    (hfar : ∀ q ∈ S.seed.support,
      (Tile.MRW20.theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) :
    Tile.MRW20.Pumpable S P ∨ Tile.MRW20.FragilePath S P := by
  classical
  obtain ⟨m, hm, hhit, hbefore⟩ :=
    Tile.ATAM.Paths.TypedWord.exists_firstIndex P.nodes
      (fun p => p 0 = P.last.1 0) ⟨P.last, List.getLast_mem _, rfl⟩
  let Q := P.take (m + 1) (Nat.succ_pos m)
  have hlast : Q.last = P.nodes[m] := by
    simpa [Q] using
      P.take_last (m + 1) (Nat.succ_pos m) (Nat.succ_le_of_lt hm)
  have hlastX : Q.last.1 0 = P.last.1 0 := by
    rw [hlast]
    exact hhit
  have hstrict :
      ∀ z ∈ Q.nodes, z ≠ Q.last → z.1 0 < Q.last.1 0 := by
    intro z hz hne
    change z ∈ P.nodes.take (m + 1) at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.length_take] at hk
    rw [hlast, List.getElem_take] at hne
    have hklen : k < P.nodes.length := by omega
    have hkm : k < m := by
      by_contra hge
      have hkm' : k = m := by omega
      subst k
      exact hne rfl
    rw [List.getElem_take, hlastX]
    have hle := heast (P.nodes[k]'hklen) (List.getElem_mem hklen)
    have hnot :
        (P.nodes[k]'hklen).1 0 ≠ P.last.1 0 := hbefore k hkm
    omega
  have hmarginQ :
      ∀ q ∈ S.seed.support,
        (Tile.MRW20.theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤
          Q.last.1 0 - q 0 := by
    intro q hq
    rw [hlastX]
    exact hfar q hq
  rcases MRW20.thm_4_6 S Q htemperature
      (hP.take (m + 1) (Nat.succ_pos m)) hstrict hmarginQ with hpump | hfragile
  · exact Or.inl
      (Tile.MRW20.pumpable_of_prefix S P (m + 1) (Nat.succ_pos m) hpump)
  · exact Or.inr
      (Tile.MRW20.fragilePath_of_prefix S P (m + 1) (Nat.succ_pos m) hfragile)
