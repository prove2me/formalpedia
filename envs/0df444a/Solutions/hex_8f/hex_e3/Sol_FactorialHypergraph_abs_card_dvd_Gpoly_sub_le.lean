-- Prove2me | solution 1 for FactorialHypergraph.abs_card_dvd_Gpoly_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:01:10.761592+00:00
-- url     : https://prove2.me/submissions/7b020bf9-2ca4-4737-803e-af1a06d733fe

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_22.hex_61.Thm_FactorialHypergraph_Gpoly_spec
import Theorems.hex_9c.hex_f3.Thm_FactorialHypergraph_Tset_exists_Ico
import Theorems.hex_ad.hex_13.Thm_FactorialHypergraph_abs_card_Ico_mod_sub_le
import Theorems.hex_7c.hex_b5.Thm_FactorialHypergraph_card_roots_Gpoly
import Theorems.hex_58.hex_fe.Thm_FactorialHypergraph_dvd_fq_congr


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L m a d : ℕ} (hm : 0 < m) (hdvd : m ∣ fq a) (hd : 0 < d)
    (hcop : Nat.Coprime d m) :
    |(((Tset L m a).filter (fun t => d ∣ Gpoly m a t)).card : ℝ)
        - ((Tset L m a).card : ℝ) * (rootCount d : ℝ) / (d : ℝ)| ≤ (rootCount d : ℝ) := by
  classical
  obtain ⟨t₀, t₁, hT⟩ := Tset_exists_Ico L m a hm
  set K := (Finset.range d).filter (fun r => d ∣ Gpoly m a r) with hK
  have hKcard : K.card = rootCount d := card_roots_Gpoly hm hdvd hd hcop
  -- divisibility of `G(t)` depends only on `t mod d`
  have hdep : ∀ t : ℕ, (d ∣ Gpoly m a t) ↔ t % d ∈ K := by
    intro t
    have hcong : (a + m * (t % d)) ≡ (a + m * t) [MOD d] :=
      Nat.ModEq.add_left a (Nat.ModEq.mul_left m (Nat.mod_modEq t d))
    have h1 : d ∣ Gpoly m a t ↔ d ∣ fq (a + m * t) := by
      constructor
      · intro h; rw [← Gpoly_spec hdvd t]; exact Dvd.dvd.mul_left h m
      · intro h; rw [← Gpoly_spec hdvd t] at h; exact Nat.Coprime.dvd_of_dvd_mul_left hcop h
    have h2 : d ∣ Gpoly m a (t % d) ↔ d ∣ fq (a + m * (t % d)) := by
      constructor
      · intro h; rw [← Gpoly_spec hdvd (t % d)]; exact Dvd.dvd.mul_left h m
      · intro h; rw [← Gpoly_spec hdvd (t % d)] at h
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop h
    rw [hK]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      exact ⟨Nat.mod_lt _ hd, h2.mpr ((dvd_fq_congr hcong).mpr (h1.mp h))⟩
    · rintro ⟨-, h⟩
      exact h1.mpr ((dvd_fq_congr hcong).mp (h2.mp h))
  -- split the count according to the residue class
  have hsplit : ((Tset L m a).filter (fun t => d ∣ Gpoly m a t)).card
      = ∑ r ∈ K, ((Tset L m a).filter (fun t => t % d = r)).card := by
    have hmem : Set.MapsTo (fun x => x % d)
        ↑((Tset L m a).filter (fun t => d ∣ Gpoly m a t)) (↑K : Set ℕ) := by
      intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hx ⊢
      exact (hdep x).mp hx.2
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    congr 1
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨ht, -⟩, hmod⟩; exact ⟨ht, hmod⟩
    · rintro ⟨ht, hmod⟩
      exact ⟨⟨ht, (hdep t).mpr (hmod ▸ hr)⟩, hmod⟩
  rw [hsplit, hT]
  push_cast
  have hrw : (∑ r ∈ K, (((Finset.Ico t₀ t₁).filter (fun t => t % d = r)).card : ℝ))
      - ((Finset.Ico t₀ t₁).card : ℝ) * (rootCount d : ℝ) / (d : ℝ)
      = ∑ r ∈ K, ((((Finset.Ico t₀ t₁).filter (fun t => t % d = r)).card : ℝ)
          - ((Finset.Ico t₀ t₁).card : ℝ) / (d : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hKcard]
    ring
  rw [hrw]
  have hbound : ∀ r ∈ K, |(((Finset.Ico t₀ t₁).filter (fun t => t % d = r)).card : ℝ)
      - ((Finset.Ico t₀ t₁).card : ℝ) / (d : ℝ)| ≤ 1 := by
    intro r hr
    have : r < d := Finset.mem_range.mp (Finset.mem_filter.mp (hK ▸ hr)).1
    exact abs_card_Ico_mod_sub_le t₀ t₁ d r hd this
  calc |∑ r ∈ K, ((((Finset.Ico t₀ t₁).filter (fun t => t % d = r)).card : ℝ)
          - ((Finset.Ico t₀ t₁).card : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ K, |(((Finset.Ico t₀ t₁).filter (fun t => t % d = r)).card : ℝ)
          - ((Finset.Ico t₀ t₁).card : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ K, (1 : ℝ) := Finset.sum_le_sum hbound
    _ = (rootCount d : ℝ) := by rw [Finset.sum_const, hKcard]; simp
end FactorialHypergraph
