-- Prove2me | solution 1 for Erdos910.Rudin.Plane.stepA
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:41:23.083808+00:00
-- url     : https://prove2.me/submissions/2dbaf3c4-d4a8-4430-ac28-0fd18c07b14e

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step
import Theorems.hex_15.hex_a0.Thm_Erdos910_Rudin_Plane_resolve
import Theorems.hex_fb.hex_92.Thm_Erdos910_Rudin_Plane_GB_mono
import Theorems.hex_63.hex_7f.Thm_Erdos910_Rudin_Plane_mem_composant_of_height
import Theorems.hex_bd.hex_f9.Thm_Erdos910_Rudin_Plane_Inv_replace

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

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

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

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

theorem phi_inj_U {x y x' y' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (h : (stage U.k).φ (x, y) = (stage U.k).φ (x', y')) : x = x' ∧ y = y' := by
  have := (stage U.k).emb.inj (mem_rect_U U hx hy) (mem_rect_U U hx' hy') h
  simpa only [Prod.mk.injEq] using this

variable {U} in
theorem RelOpen.diff_closed {C K : Set ℝ} (hC : RelOpen U C) (hK : IsClosed K) :
    RelOpen U (C \ K) := by
  refine ⟨sdiff_subset.trans hC.1, fun y hy => ?_⟩
  obtain ⟨ε, hε, h⟩ := hC.2 y hy.1
  obtain ⟨ε', hε', h'⟩ := Metric.isOpen_iff.1 hK.isOpen_compl y hy.2
  refine ⟨min ε ε', lt_min hε hε', fun y' hy' hd => ⟨h y' hy' (lt_of_lt_of_le hd (min_le_left _ _)),
    h' ?_⟩⟩
  rw [mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_right _ _)

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section steps

variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)

variable {A B U r Ω}

theorem rel_refl (st : St) : Rel st st :=
  ⟨fun Z hZ => ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩, fun _ _ h => h⟩

/-- The leaf over a height is unique. -/
theorem Inv.leaf_eq {st : St} (hI : Inv A B U r Ω st) {β β' : Box} (hβ : β ∈ st.L)
    (hβ' : β' ∈ st.L) {y : ℝ} (hy : y ∈ β.C) (hy' : y ∈ β'.C) : β = β' := by
  by_contra h
  exact Set.disjoint_left.1 (hI.disj β hβ β' hβ' h) hy hy'

end steps

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}
theorem solution (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    {st : St} (hI : Inv A B U r Ω st) (p : E) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ ATask A U p st' := by
  by_cases hpA : p ∈ A
  swap
  · exact ⟨st, hI, rel_refl st, fun h => absurd h hpA⟩
  by_cases hex : ∃ x y, p = (stage U.k).φ (x, y) ∧ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∧ y ∈ heights U
  swap
  · exact ⟨st, hI, rel_refl st, fun _ x y hp hx hy => absurd ⟨x, y, hp, hx, hy⟩ hex⟩
  obtain ⟨x, y, rfl, hx, hy⟩ := hex
  have hcoord : ∀ x' y', (stage U.k).φ (x, y) = (stage U.k).φ (x', y') →
      x' ∈ Ioo (U.i : ℝ) (U.j + 1) → y' ∈ heights U → x' = x ∧ y' = y := fun x' y' he hx' hy' => by
    have := phi_inj_U U (Ioo_subset_Icc_self hx) (heights_subset_Icc U hy)
      (Ioo_subset_Icc_self hx') (heights_subset_Icc U hy') he
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨β, hβ, hyβ⟩ := hI.cover y hy
  by_cases hxβ : x ∈ Icc β.a β.b
  swap
  · refine ⟨st, hI, rel_refl st, fun _ x' y' he hx' hy' Z hZ hyZ => ?_⟩
    obtain ⟨rfl, rfl⟩ := hcoord x' y' he hx' hy'
    rw [hI.leaf_eq hZ hβ hyZ hyβ]; exact hxβ
  obtain ⟨S, hS, hSA, hG, hlam⟩ := hI.lam β hβ
  have hok := hI.ok β hβ
  have hyF : y ∉ st.heights := by
    rintro ⟨m, xq, hq⟩
    have hqB := (hI.ptB m xq y hq).1
    have hxq := hI.ptin m xq y hq β hβ hyβ
    exact hcomp ((stage U.k).φ (x, y))
      ⟨⟨_, mem_composant_of_height U (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hx) hy, hpA⟩,
        ⟨_, mem_composant_of_height U (Ioo_subset_Icc_self hx)
          (hok.a_mem (Ioo_subset_Icc_self hxq)) hy, hqB⟩⟩
  obtain ⟨β', hok', hG', hC'c, hyC', hC'β, hC'F, ha', hb', hx'⟩ :=
    resolve hS.1 hok hG hxβ hyβ (fun h => Set.disjoint_left.1 hSA h hpA) hI.fin hyF
  set β₂ : Box := ⟨β.a, β.b, β.C \ β'.C⟩ with hβ₂def
  have hok₂ : β₂.Ok U := ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.diff_closed hC'c⟩
  obtain ⟨hI', hR⟩ := hI.replace hβ (β₁ := β') (β₂ := β₂) (union_diff_cancel hC'β)
    disjoint_sdiff_right hok' hok₂ ⟨S, hS, hSA, hG', hlam⟩
    ⟨S, hS, hSA, GB.mono hS.1 hok hG hok₂.2.2.2 sdiff_subset, hlam⟩ ha' hb' le_rfl le_rfl
    (fun m xq yq hq hyq => absurd ⟨m, xq, hq⟩ (Set.disjoint_left.1 hC'F hyq))
    (fun m xq yq hq hyq => hI.ptin m xq yq hq β hβ hyq.1)
  refine ⟨_, hI', hR, fun _ x' y' he hx'' hy' Z hZ hyZ => ?_⟩
  obtain ⟨rfl, rfl⟩ := hcoord x' y' he hx'' hy'
  rcases hZ with ⟨hZ, hZβ⟩ | rfl | rfl
  · exact absurd (hI.leaf_eq hZ hβ hyZ hyβ) hZβ
  · exact hx'
  · exact absurd hyC' hyZ.2
