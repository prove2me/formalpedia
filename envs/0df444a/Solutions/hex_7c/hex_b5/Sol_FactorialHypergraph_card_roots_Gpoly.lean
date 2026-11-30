-- Prove2me | solution 1 for FactorialHypergraph.card_roots_Gpoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:45:24.240127+00:00
-- url     : https://prove2.me/submissions/911d29ec-4efe-486d-b7e1-e96b41ff6b44

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_22.hex_61.Thm_FactorialHypergraph_Gpoly_spec
import Theorems.hex_58.hex_fe.Thm_FactorialHypergraph_dvd_fq_congr


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m a d : ℕ} (_hm : 0 < m) (hdvd : m ∣ fq a) (hd : 0 < d)
    (hcop : Nat.Coprime d m) :
    ((Finset.range d).filter (fun r => d ∣ Gpoly m a r)).card = rootCount d := by
  classical
  -- `d ∣ G(t) ↔ d ∣ f(a + m t)`
  have hiff : ∀ t : ℕ, d ∣ Gpoly m a t ↔ d ∣ fq (a + m * t) := by
    intro t
    constructor
    · intro h
      rw [← Gpoly_spec hdvd t]
      exact Dvd.dvd.mul_left h m
    · intro h
      rw [← Gpoly_spec hdvd t] at h
      exact (Nat.Coprime.dvd_of_dvd_mul_left hcop h)
  -- the affine map is injective modulo `d`
  have hinj : ∀ x ∈ Finset.range d, ∀ y ∈ Finset.range d,
      (a + m * x) % d = (a + m * y) % d → x = y := by
    intro x hx y hy hxy
    simp only [Finset.mem_range] at hx hy
    have h1 : a + m * x ≡ a + m * y [MOD d] := hxy
    have h2 : m * x ≡ m * y [MOD d] := (Nat.ModEq.add_left_cancel' a h1)
    have h3 : x ≡ y [MOD d] := (Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime, Nat.gcd_comm] using hcop) h2)
    exact Nat.ModEq.eq_of_lt_of_lt h3 hx hy
  refine Finset.card_bij (fun r _ => (a + m * r) % d) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ hd, ?_⟩
    exact (dvd_fq_congr (Nat.mod_modEq (a + m * r) d)).mpr ((hiff r).mp hr.2)
  · intro x hx y hy hxy
    exact hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    -- surjectivity: the affine map permutes `range d`
    have himg : (Finset.range d).image (fun r => (a + m * r) % d) = Finset.range d := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨r, _, rfl⟩ := hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
      · rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)]
    have : s ∈ (Finset.range d).image (fun r => (a + m * r) % d) := by
      rw [himg]; exact Finset.mem_range.mpr hs.1
    simp only [Finset.mem_image, Finset.mem_range] at this
    obtain ⟨r, hr, hrs⟩ := this
    refine ⟨r, ?_, hrs⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hr, (hiff r).mpr ?_⟩
    have hcong : (a + m * r) ≡ s [MOD d] := by
      unfold Nat.ModEq
      rw [hrs, Nat.mod_eq_of_lt hs.1]
    exact (dvd_fq_congr hcong).mpr hs.2
end FactorialHypergraph
