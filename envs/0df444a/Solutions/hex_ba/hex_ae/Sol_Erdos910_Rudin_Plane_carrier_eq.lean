-- Prove2me | solution 1 for Erdos910.Rudin.Plane.carrier_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:09.080184+00:00
-- url     : https://prove2.me/submissions/84356f4c-6b81-4381-8b84-77b8fabf1cd0

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_65.hex_c5.Thm_Erdos910_Rudin_Chains_Emb_not_mem_interior_image
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem mem_Islice_iff {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) :
    (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1) ↔ y ∈ heights U := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  exact ⟨fun h => Islice_indep _ (Section.inRun U hx hiX) h,
    fun h => Islice_indep _ (Section.inRun U hiX hx) h⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

theorem I_inter_links :
    Q.I ∩ U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  rw [I_eq U.k, Section.links_eq, ← (stage U.k).emb.inj.image_inter (Islice_subset_rect _ _)
    (box_subset_rect U subset_rfl subset_rfl)]
  congr 1
  ext ⟨x, y⟩
  exact ⟨fun h => ⟨h.2.1, (mem_Islice_iff U h.2.1).1 h.1⟩,
    fun h => ⟨(mem_Islice_iff U h.1).2 h.2, h.1, heights_subset_Icc U h.2⟩⟩

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q)
theorem solution : U.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  set S := stage U.k
  set X := Icc (U.i : ℝ) (U.j + 1)
  have hXr := box_subset_rect U (subset_refl X) subset_rfl
  have hinter := I_inter_links U
  have hHo := heights_subset_Ioo U
  have hHc := heights_subset_Icc U
  apply Subset.antisymm
  · rintro q ⟨hqI, hqint⟩
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ :=
      (hinter ▸ ⟨hqI, interior_subset hqint⟩ : q ∈ S.φ '' (X ×ˢ heights U))
    have hy01 := hHc hy
    rw [Section.links_eq] at hqint
    have hxr : ((x, y) : ℝ × ℝ) ∈ rect S.L := hXr ⟨hx, hy01⟩
    have edge : ∀ x₀ : ℝ, (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        ((x₀ + δ, y) ∈ rect S.L ∧ (x₀ + δ, y) ∉ X ×ˢ Icc (0 : ℝ) 1) ∨
        ((x₀ - δ, y) ∈ rect S.L ∧ (x₀ - δ, y) ∉ X ×ˢ Icc (0 : ℝ) 1)) → x ≠ x₀ := by
      intro x₀ hδ hx₀
      subst hx₀
      refine S.emb.not_mem_interior_image hXr hxr (fun ε hε => ?_) hqint
      obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ < ε :=
        ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num), min_le_right _ _,
          (min_le_left _ _).trans_lt (half_lt_self hε)⟩
      rcases hδ δ hδ0 hδ1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨_, h1, h2, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, show x + δ - x = δ by ring,
          abs_of_pos hδ0, max_eq_left hδ0.le]
        exact hδε
      · refine ⟨_, h1, h2, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, show x - δ - x = -δ by ring, abs_neg,
          abs_of_pos hδ0, max_eq_left hδ0.le]
        exact hδε
    have hxi : x ≠ U.i := edge _ fun δ hδ0 hδ1 => Or.inr
      ⟨⟨⟨by linarith, by linarith⟩, hy01⟩, fun h => by linarith [h.1.1]⟩
    have hxj : x ≠ U.j + 1 := edge _ fun δ hδ0 hδ1 => Or.inl
      ⟨⟨⟨by linarith, by linarith⟩, hy01⟩, fun h => by linarith [h.1.2]⟩
    exact ⟨_, ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hxi), lt_of_le_of_ne hx.2 hxj⟩, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨(hinter ▸ ⟨_, ⟨Ioo_subset_Icc_self hx, hy⟩, rfl⟩ :
      S.φ (x, y) ∈ Q.I ∩ U.links).1, ?_⟩
    rw [Section.links_eq]
    refine interior_mono (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) ?_
    refine S.emb.image_subset_interior (s := Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights U)
      (prod_mono subset_rfl hHo) (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
      (isOpen_Ioo.prod isOpen_Ioo) ⟨_, ⟨hx, hy⟩, rfl⟩
