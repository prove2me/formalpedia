-- Prove2me | solution 1 for SurrealSumMission_probability_vitali_infinitesimal
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:34:02.76028+00:00
-- url     : https://prove2.me/submissions/d8c870b2-c473-4e0c-b479-9f82f87914cc

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike
import Definitions.hex_10.hex_2e.Def_SurrealSumMission_SurrealProbability

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem solution
    (Ω : Type*) (μ : SurrealSumMission_SurrealProbability F Ω)
    (hS : SurrealSumMission_IsSurrealSum F μ.S)
    (hω : μ.S.S (fun _ => (1 : F)) = SurrealSumMission_omega F)
    (V : Set Ω) (T : ℕ → Ω → Ω)
    (hdisj : Pairwise (fun i j => Disjoint (T i '' V) (T j '' V)))
    (hcover : (⋃ i, T i '' V) = Set.univ)
    (hinv : ∀ i, μ.P (T i '' V) = μ.P V) :
    0 < μ.P V ∧ SurrealSumMission_IsInfinitesimal F (μ.P V) := by
  let L : Set F := Set.range fun n : ℕ => (n : F)
  have hsep : ∀ l ∈ L, ∀ r ∈ (∅ : Set F), l < r := by
    intro l hl r hr
    simp at hr
  have hbetween := SurrealSumMission_SurrealLike.cut_between (F := F)
    (L := L) (R := (∅ : Set F)) hsep
  have hω_pos : (0 : F) < SurrealSumMission_omega F := by
    simpa [SurrealSumMission_omega, L] using hbetween.1 0 ⟨0, by norm_num⟩
  have hnω : ∀ n : ℕ, (n : F) < SurrealSumMission_omega F := by
    intro n
    simpa [SurrealSumMission_omega, L] using hbetween.1 (n : F) ⟨n, rfl⟩
  have hsum : μ.S.S (fun _ : ℕ => μ.P V) = 1 := by
    have hca := μ.countable_add (fun i => T i '' V) hdisj
    rw [hcover, μ.univ] at hca
    have hfun : (fun i => μ.P (T i '' V)) = (fun _ : ℕ => μ.P V) := by
      funext i
      exact hinv i
    rw [hfun] at hca
    exact hca.symm
  have hscale := μ.S.scale (μ.P V) (fun _ : ℕ => (1 : F))
  have hfun2 : (fun n : ℕ => μ.P V * (1 : F)) = (fun _ : ℕ => μ.P V) := by
    funext n
    ring
  rw [hfun2, hω] at hscale
  have hmul : μ.P V * SurrealSumMission_omega F = 1 := by
    rw [← hscale]
    exact hsum
  have hω_ne : SurrealSumMission_omega F ≠ 0 := ne_of_gt hω_pos
  have hPV : μ.P V = (1 : F) / SurrealSumMission_omega F := by
    apply (eq_div_iff hω_ne).2
    simpa [mul_comm] using hmul
  constructor
  · rw [hPV]
    exact one_div_pos.mpr hω_pos
  · intro n hn
    rw [hPV, abs_of_pos (one_div_pos.mpr hω_pos)]
    have hnpos : (0 : F) < (n : F) := by exact_mod_cast hn
    exact one_div_lt_one_div_of_lt hnpos (hnω n)

