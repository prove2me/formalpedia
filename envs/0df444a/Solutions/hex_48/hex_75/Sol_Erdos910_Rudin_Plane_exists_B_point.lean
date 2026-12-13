-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_B_point
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:46:02.610501+00:00
-- url     : https://prove2.me/submissions/50784d49-e231-4381-819b-00b2fba2818e

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_bf.hex_dd.Thm_Erdos910_Rudin_Plane_near_e0
import Theorems.hex_48.hex_c4.Thm_Erdos910_Rudin_Plane_near_e1
import Theorems.hex_54.hex_dc.Thm_Erdos910_Rudin_Plane_exists_block
import Theorems.hex_3b.hex_5e.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg
import Theorems.hex_a4.hex_e3.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg_prime
import Theorems.hex_4e.hex_40.Thm_Erdos910_Rudin_Plane_mem_G_of_parts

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

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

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

variable {U} in
theorem RelOpen.mono_heights {C : Set ℝ} (hC : RelOpen U C) {y : ℝ} (hy : y ∈ C) :
    ∃ ε > 0, heights U ∩ Ioo (y - ε) (y + ε) ⊆ C := by
  obtain ⟨ε, hε, h⟩ := hC.2 y hy
  exact ⟨ε, hε, fun y' hy' => h y' hy'.1 (by rw [abs_lt]; constructor <;> linarith [hy'.2.1, hy'.2.2])⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.y_mem (h : β.Ok U) {y : ℝ} (hy : y ∈ β.C) : y ∈ Icc (0 : ℝ) 1 :=
  heights_subset_Icc U (h.2.2.2.1 hy)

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
variable {U : Section Q}
theorem solution {S B : Set E} (hSc : IsClosed S) {β : Box} (hβ : β.Ok U)
    (hG : GB U S β) (hlam : ∀ W ∈ Q.G S, (W.carrier ∩ B).Nonempty) {O' : Set ℝ}
    (hO' : RelOpen U O') (hOC : O' ⊆ β.C) {y₀ : ℝ} (hy₀ : y₀ ∈ O') :
    ∃ x y, x ∈ Ioo β.a β.b ∧ y ∈ O' ∧ (stage U.k).φ (x, y) ∈ B := by
  obtain ⟨hSe, A', B', hsp⟩ := hG
  have hsp' := hsp
  obtain ⟨hAB, hd, hA, hB, -, -⟩ := hsp'
  have hβ' := hβ
  obtain ⟨hab0, hab, hb0, hC⟩ := hβ'
  obtain ⟨η₀, hη₀, hn0⟩ := near_e0 hSc hβ hSe hsp (hOC hy₀)
  obtain ⟨η₁, hη₁, hn1⟩ := near_e1 hSc hβ hSe hsp (hOC hy₀)
  obtain ⟨εO, hεO, hOsub⟩ := hO'.mono_heights hy₀
  set η := min (min η₀ η₁) (min εO ((β.b - β.a) / 2)) with hηdef
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (lt_min hεO (by linarith))
  have hη0 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hηO : η ≤ εO := (min_le_right _ _).trans (min_le_left _ _)
  have hηw : η ≤ (β.b - β.a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, u, v, g, hor, -, -, hsub, himg, hend⟩ := exists_block U (hC.1 (hOC hy₀))
    (x₁ := β.a + η / 2) (x₂ := β.b - η / 2) (by linarith) (by linarith) (by linarith)
    (show 0 < η / 4 by linarith)
  set Y := g '' heights W with hYdef
  have hYO : Y ⊆ O' := fun y hy => hOsub ⟨(hsub hy).1, by linarith [(hsub hy).2.1],
    by linarith [(hsub hy).2.2]⟩
  have hYC : Y ⊆ β.C := hYO.trans hOC
  have hYn : ∀ y ∈ Y, |y - y₀| < η := fun y hy => by
    rw [abs_lt]; constructor <;> linarith [(hsub hy).2.1, (hsub hy).2.2]
  -- the two ends of the block, in the coordinates of `U`
  have hmin : min u v ∈ Ioo (β.a + η / 4) (β.a + 3 * η / 4) ∧
      max u v ∈ Ioo (β.b - 3 * η / 4) (β.b - η / 4) := by
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨hm1, hm2⟩, ⟨hM1, hM2⟩⟩ := hmin
  have hcar : W.carrier = (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ Y) := by
    rw [carrier_eq]; exact himg _ subset_rfl
  have hWreg : W.carrier ⊆ β.reg U := by
    rw [hcar]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(x, y), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hYC hy⟩, rfl⟩
  have hseg : ∀ y ∈ Y, ∀ x ∈ Ioo (min u v) (max u v), (stage U.k).φ (x, y) ∈ W.carrier :=
    fun y hy x hx => by rw [hcar]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hzA : ∀ y ∈ Y, ∀ x ∈ Ioo β.a (β.a + η), (stage U.k).φ (x, y) ∈ A' := fun y hy x hx =>
    hn0 x ⟨hx.1, by linarith [hx.2]⟩ y (hYC hy) (by linarith [hYn y hy])
  have hzB : ∀ y ∈ Y, ∀ x ∈ Ioo (β.b - η) β.b, (stage U.k).φ (x, y) ∈ B' := fun y hy x hx =>
    hn1 x ⟨by linarith [hx.1], hx.2⟩ y (hYC hy) (by linarith [hYn y hy])
  have hnS : ∀ w ∈ A' ∪ B', w ∉ S := fun w hw hwS => by
    rw [← hAB] at hw; exact hw.2 hwS
  -- the left and right ends of the block
  have hL : ∀ y ∈ Y, (stage U.k).φ (min u v, y) ∈ A' ∧
      (stage U.k).φ (min u v, y) ∈ closure (W.carrier ∩ A') := fun y hy =>
    ⟨hzA y hy _ ⟨by linarith, by linarith⟩,
      mem_closure_of_seg (s := min u v + η / 4) (by linarith)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hβ.y_mem (hYC hy))
        fun x hx => ⟨hseg y hy x ⟨hx.1, by linarith [hx.2]⟩,
          hzA y hy x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
  have hR : ∀ y ∈ Y, (stage U.k).φ (max u v, y) ∈ B' ∧
      (stage U.k).φ (max u v, y) ∈ closure (W.carrier ∩ B') := fun y hy =>
    ⟨hzB y hy _ ⟨by linarith, by linarith⟩,
      mem_closure_of_seg_prime (s := max u v - η / 4) (by linarith)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hβ.y_mem (hYC hy))
        fun x hx => ⟨hseg y hy x ⟨by linarith [hx.1], hx.2⟩,
          hzB y hy x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
  have he0 : W.end0 = (stage U.k).φ '' ({u} ×ˢ Y) := by
    rw [end0_eq]; ext z; constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(u, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t ht).1).symm⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.i : ℝ), t), ⟨mem_singleton _, ht⟩, (hend t ht).1⟩
  have he1 : W.end1 = (stage U.k).φ '' ({v} ×ˢ Y) := by
    rw [end1_eq]; ext z; constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(v, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t ht).2).symm⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.j : ℝ) + 1, t), ⟨mem_singleton _, ht⟩, (hend t ht).2⟩
  have hSP : Disjoint S (A' ∪ B') := Set.disjoint_left.2 fun w hwS hw => hnS w hw hwS
  have hcov : W.carrier \ S ⊆ A' ∪ B' := fun w hw => by rw [← hAB]; exact ⟨hWreg hw.1, hw.2⟩
  have hWG : W ∈ Q.G S := by
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv] at hL; rw [max_eq_right huv] at hR
      refine mem_G_of_parts hA hB hd hSP hcov ?_ ?_ ?_
      · rw [Section.ends, he0, he1]
        refine Set.disjoint_left.2 fun w hwS hw => ?_
        rcases hw with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ <;>
          rw [mem_singleton_iff] at hx <;> subst hx
        · exact hnS _ (Or.inl (hL y hy).1) hwS
        · exact hnS _ (Or.inr (hR y hy).1) hwS
      · rw [he0]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hL y hy).2
      · rw [he1]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hR y hy).2
    · rw [min_eq_right huv] at hL; rw [max_eq_left huv] at hR
      refine mem_G_of_parts hB hA hd.symm (by rwa [union_comm])
        (by rw [union_comm]; exact hcov) ?_ ?_ ?_
      · rw [Section.ends, he0, he1]
        refine Set.disjoint_left.2 fun w hwS hw => ?_
        rcases hw with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ <;>
          rw [mem_singleton_iff] at hx <;> subst hx
        · exact hnS _ (Or.inr (hR y hy).1) hwS
        · exact hnS _ (Or.inl (hL y hy).1) hwS
      · rw [he0]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hR y hy).2
      · rw [he1]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hL y hy).2
  obtain ⟨w, hwW, hwB⟩ := hlam W hWG
  rw [hcar] at hwW
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwW
  exact ⟨x, y, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hYO hy, hwB⟩
