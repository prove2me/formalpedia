-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_root_box
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:41:22.547073+00:00
-- url     : https://prove2.me/submissions/64ee1b4a-c8be-4466-be7e-26d3343ec69f

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_2e.hex_a3.Thm_Erdos910_Rudin_Plane_side_subset
import Theorems.hex_12.hex_e9.Thm_Erdos910_Rudin_Plane_Box_Ok_reg_eq
import Theorems.hex_3b.hex_5e.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg
import Theorems.hex_a4.hex_e3.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg_prime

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

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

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

theorem isCompact_heights : IsCompact (heights U) :=
  isCompact_Icc.of_isClosed_subset ((isClosed_Islice _ _).preimage (by fun_prop))
    (heights_subset_Icc U)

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

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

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

theorem mem_carrier_of {x y : ℝ} (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ U.carrier := by
  rw [carrier_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem relOpen_heights : RelOpen U (heights U) :=
  ⟨subset_rfl, fun _ _ => ⟨1, one_pos, fun _ h _ => h⟩⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.a_mem_prime (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Ioo (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.reg_subset (h : β.Ok U) : β.reg U ⊆ U.carrier := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact mem_carrier_of U (h.a_mem_prime (Ioo_subset_Icc_self hx)) (h.2.2.2.1 hy)

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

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
theorem solution {S : Set E} (hSc : IsClosed S) {U : Section Q} (hU : U ∈ Q.G S) :
    ∃ r > 0, (U.i : ℝ) + r < U.j + 1 - r ∧ GB U S ⟨U.i + r, U.j + 1 - r, heights U⟩ := by
  have hU' := hU
  obtain ⟨hSU, A, B, hAB, hdisj, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hU'
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hboxU : ∀ {s t : Set ℝ}, s ⊆ Icc (U.i : ℝ) (U.j + 1) → t ⊆ Icc 0 1 →
      s ×ˢ t ⊆ rect (stage U.k).L := fun hs ht => box_subset_rect U hs ht
  -- `S` stays away from the ends of `U`
  set K := (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) ∩ (stage U.k).φ ⁻¹' S
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_heights U)).of_isClosed_subset
      (((stage U.k).emb.cont.mono (hboxU subset_rfl (heights_subset_Icc U))).preimage_isClosed_of_isClosed
        (isCompact_Icc.prod (isCompact_heights U)).isClosed hSc) inter_subset_left
  have hKend : ∀ p ∈ K, (U.i : ℝ) < p.1 ∧ p.1 < U.j + 1 := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hS'⟩
    refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
    · subst h
      have : (stage U.k).φ ((U.i : ℝ), y) ∈ U.end0 := by
        rw [end0_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
      exact Set.disjoint_left.1 hSU hS' (Or.inl this)
    · subst h
      have : (stage U.k).φ ((U.j : ℝ) + 1, y) ∈ U.end1 := by
        rw [end1_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
      exact Set.disjoint_left.1 hSU hS' (Or.inr this)
  obtain ⟨ε, hε, hε2, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ p ∈ K, (U.i : ℝ) + ε ≤ p.1 ∧ p.1 ≤ U.j + 1 - ε := by
    by_cases hK : K.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hK
        (f := fun p : ℝ × ℝ => min (p.1 - U.i) (U.j + 1 - p.1)) (by fun_prop)
      have hpos : 0 < min (p₀.1 - U.i) (U.j + 1 - p₀.1) := by
        have := hKend p₀ hp₀; exact lt_min (by linarith) (by linarith)
      refine ⟨min (min (p₀.1 - U.i) (U.j + 1 - p₀.1)) (1 / 2), lt_min hpos (by norm_num),
        min_le_right _ _, fun p hp => ?_⟩
      have h1 := hmin hp
      simp only [mem_ofPred_eq] at h1
      have h2 : min (min (p₀.1 - U.i) (U.j + 1 - p₀.1)) (1 / 2) ≤
          min (p.1 - U.i) (U.j + 1 - p.1) := (min_le_left _ _).trans h1
      exact ⟨by linarith [h2.trans (min_le_left _ _)], by linarith [h2.trans (min_le_right _ _)]⟩
    · exact ⟨1 / 2, by norm_num, le_rfl, fun p hp => absurd ⟨p, hp⟩ hK⟩
  have hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1), (x < U.i + ε ∨ U.j + 1 - ε < x) →
      ∀ y ∈ heights U, (stage U.k).φ (x, y) ∉ S := by
    intro x hx hxe y hy hS'
    have := hεK (x, y) ⟨⟨Ioo_subset_Icc_self hx, hy⟩, hS'⟩
    rcases hxe with h | h
    · linarith [this.1]
    · linarith [this.2]
  have TA := side_subset hA hB hOA hOB hdisj hAB hε hε2 (Or.inl rfl)
    (fun x hx y hy => hnoS x hx.1 (Or.inl hx.2.2) y hy)
    (by intro y hy; apply h0; rw [end0_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  have TB := side_subset hB hA hOB hOA hdisj.symm (by rw [union_comm]; exact hAB) hε hε2
    (Or.inr rfl) (fun x hx y hy => hnoS x hx.1 (Or.inr hx.2.1) y hy)
    (by intro y hy; apply h1; rw [end1_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  -- the box
  set β : Box := ⟨U.i + ε / 2, U.j + 1 - ε / 2, heights U⟩ with hβdef
  have hβ : β.Ok U := ⟨by simp only [hβdef]; linarith, by simp only [hβdef]; linarith,
    by simp only [hβdef]; linarith, relOpen_heights U⟩
  obtain ⟨O', hO', hreg⟩ := hβ.reg_eq
  have hregU : β.reg U ⊆ U.carrier := hβ.reg_subset
  have hAU : A ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inl hw
  have hBU : B ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inr hw
  have hxA : ∀ x ∈ Ioo ((U.i : ℝ) + ε / 4) ((U.i : ℝ) + 3 * ε / 4), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ A := fun x hx y hy =>
    TA x ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2]⟩ y hy
  have hxB : ∀ x ∈ Ioo ((U.j : ℝ) + 1 - 3 * ε / 4) ((U.j : ℝ) + 1 - ε / 4), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ B := fun x hx y hy =>
    TB x ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2]⟩ y hy
  refine ⟨ε / 2, by linarith, by linarith, ?_, A ∩ β.reg U, B ∩ β.reg U, ?_,
    hdisj.mono inter_subset_left inter_subset_left,
    ⟨OA ∩ O', hOA.inter hO', by rw [hA, hreg]; ext; simp only [mem_inter_iff]; tauto⟩,
    ⟨OB ∩ O', hOB.inter hO', by rw [hB, hreg]; ext; simp only [mem_inter_iff]; tauto⟩, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun w hwS hw => ?_
    rcases hw with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ <;>
      rw [mem_singleton_iff] at hx <;> subst hx
    · exact (hAU (hxA _ ⟨by linarith, by linarith⟩ y hy)).2 hwS
    · exact (hBU (hxB _ ⟨by linarith, by linarith⟩ y hy)).2 hwS
  · ext w
    constructor
    · rintro ⟨hw, hwS⟩
      have : w ∈ A ∪ B := by rw [← hAB]; exact ⟨hregU hw, hwS⟩
      rcases this with h | h
      exacts [Or.inl ⟨h, hw⟩, Or.inr ⟨h, hw⟩]
    · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
      exacts [⟨hw, (hAU h).2⟩, ⟨hw, (hBU h).2⟩]
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    refine mem_closure_of_seg (s := (U.i : ℝ) + 3 * ε / 4) (by linarith)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (heights_subset_Icc U hy)
      fun x hx => by
        simp only at hx
        exact ⟨hxA x ⟨by linarith [hx.1], hx.2⟩ y hy,
          ⟨(x, y), ⟨⟨hx.1, show x < (U.j : ℝ) + 1 - ε / 2 by linarith [hx.2]⟩, hy⟩, rfl⟩⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    refine mem_closure_of_seg_prime (s := (U.j : ℝ) + 1 - 3 * ε / 4) (by linarith)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (heights_subset_Icc U hy)
      fun x hx => by
        simp only at hx
        exact ⟨hxB x ⟨hx.1, by linarith [hx.2]⟩ y hy,
          ⟨(x, y), ⟨⟨show (U.i : ℝ) + ε / 2 < x by linarith [hx.1], hx.2⟩, hy⟩, rfl⟩⟩
