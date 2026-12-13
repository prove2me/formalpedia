-- Prove2me | solution 1 for Erdos910.Rudin.Plane.mem_G_of_isBlock
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:42:40.330663+00:00
-- url     : https://prove2.me/submissions/36b54ef8-3ae6-4102-acdd-1f66034d415d

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_98.hex_4c.Thm_Erdos910_Rudin_Plane_closure_diff_carrier
import Theorems.hex_2e.hex_a3.Thm_Erdos910_Rudin_Plane_side_subset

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

theorem ends_subset_closure (U : Section Q) : U.ends ⊆ closure U.carrier := by
  rw [← closure_diff_carrier]; exact sdiff_subset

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

theorem ends_subset (U : Section Q) : U.ends ⊆ closure U.carrier \ U.carrier :=
  union_subset inter_subset_left inter_subset_left

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

end piece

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
theorem solution {S : Set E} (hS : IsSeparator Q.I S) {U V : Section Q}
    (hU : U ∈ Q.G S) (hUV : U.IsBlock V) : V ∈ Q.G (S ∩ U.carrier) := by
  have hSc : IsClosed S := hS.1
  obtain ⟨hk, hVi, hUj⟩ := hUV
  obtain ⟨hSU, A, B, hAB, hdisj, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hU
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨vi1, vij, vL⟩ := Section.bounds V
  have hVi' : (V.i : ℝ) ≤ U.i := by exact_mod_cast hVi
  have hUj' : (U.j : ℝ) ≤ V.j := by exact_mod_cast hUj
  have hinj := (stage V.k).emb.inj
  have hφ : (stage U.k).φ = (stage V.k).φ := by rw [hk]
  have hLk : (stage U.k).L = (stage V.k).L := by rw [hk]
  have hH : heights U = heights V := by
    ext y
    show ((U.i : ℝ), y) ∈ Islice _ (U.k + 1) ↔ _
    rw [hk]
    exact mem_Islice_iff V ⟨hVi', by linarith⟩
  have hcU : U.carrier = (stage V.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights V) := by
    rw [carrier_eq, hφ, hH]
  have hAU : A ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inl hw
  have hBU : B ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inr hw
  have hUV : U.carrier ⊆ V.carrier := by
    rw [hcU, carrier_eq]
    exact image_mono (prod_mono (Ioo_subset_Ioo hVi' (by linarith)) subset_rfl)
  have hboxV : ∀ {s t : Set ℝ}, s ⊆ Icc (V.i : ℝ) (V.j + 1) → t ⊆ Icc 0 1 →
      s ×ˢ t ⊆ rect (stage V.k).L := fun hs ht => box_subset_rect V hs ht
  have hUI : Icc (U.i : ℝ) (U.j + 1) ⊆ Icc (V.i : ℝ) (V.j + 1) :=
    Icc_subset_Icc hVi' (by linarith)
  -- `S` stays away from the ends of `U`
  set K := (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights V) ∩ (stage V.k).φ ⁻¹' S
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_heights V)).of_isClosed_subset
      (((stage V.k).emb.cont.mono (hboxV hUI (heights_subset_Icc V))).preimage_isClosed_of_isClosed
        (isCompact_Icc.prod (isCompact_heights V)).isClosed hSc) inter_subset_left
  have hKend : ∀ p ∈ K, (U.i : ℝ) < p.1 ∧ p.1 < U.j + 1 := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hS'⟩
    refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
    · subst h
      have : (stage V.k).φ ((U.i : ℝ), y) ∈ U.end0 := by
        rw [end0_eq, hφ, hH]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
      exact Set.disjoint_left.1 hSU hS' (Or.inl this)
    · subst h
      have : (stage V.k).φ ((U.j : ℝ) + 1, y) ∈ U.end1 := by
        rw [end1_eq, hφ, hH]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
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
      have h2 : min (min (p₀.1 - U.i) (U.j + 1 - p₀.1)) (1 / 2) ≤ min (p.1 - U.i) (U.j + 1 - p.1) :=
        (min_le_left _ _).trans h1
      exact ⟨by linarith [h2.trans (min_le_left _ _)], by linarith [h2.trans (min_le_right _ _)]⟩
    · exact ⟨1 / 2, by norm_num, le_rfl, fun p hp => absurd ⟨p, hp⟩ hK⟩
  have hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1), (x < U.i + ε ∨ U.j + 1 - ε < x) →
      ∀ y ∈ heights V, (stage V.k).φ (x, y) ∉ S := by
    intro x hx hxe y hy hS'
    have := hεK (x, y) ⟨⟨Ioo_subset_Icc_self hx, hy⟩, hS'⟩
    rcases hxe with h | h
    · linarith [this.1]
    · linarith [this.2]
  -- the two sides
  have TA := side_subset hA hB hOA hOB hdisj hAB hε hε2 (Or.inl rfl)
    (by
      intro x hx y hy
      rw [hφ]; rw [hH] at hy
      exact hnoS x hx.1 (Or.inl hx.2.2) y hy)
    (by
      intro y hy
      apply h0
      rw [end0_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  have TB := side_subset hB hA hOB hOA hdisj.symm (by rw [union_comm]; exact hAB) hε hε2
    (Or.inr rfl)
    (by
      intro x hx y hy
      rw [hφ]; rw [hH] at hy
      exact hnoS x hx.1 (Or.inr hx.2.1) y hy)
    (by
      intro y hy
      apply h1
      rw [end1_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  rw [hφ, hH] at TA TB
  -- the open sets to the left and to the right
  set Gle := (stage V.k).φ '' (Ioo 0 ((U.i : ℝ) + ε) ×ˢ Ioo 0 1)
  set Gri := (stage V.k).φ '' (Ioo ((U.j : ℝ) + 1 - ε) (stage V.k).L ×ˢ Ioo 0 1)
  have hGles : Ioo 0 ((U.i : ℝ) + ε) ×ˢ Ioo (0 : ℝ) 1 ⊆ orect (stage V.k).L := fun p hp =>
    ⟨⟨hp.1.1, by rw [← hLk]; linarith [hp.1.2]⟩, hp.2⟩
  have hGris : Ioo ((U.j : ℝ) + 1 - ε) (stage V.k).L ×ˢ Ioo (0 : ℝ) 1 ⊆ orect (stage V.k).L :=
    fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hGle : IsOpen Gle := (stage V.k).emb.isOpen _ hGles (isOpen_Ioo.prod isOpen_Ioo)
  have hGri : IsOpen Gri := (stage V.k).emb.isOpen _ hGris (isOpen_Ioo.prod isOpen_Ioo)
  -- coordinates of points of `V` in `Gle`, `Gri`
  have hVGL : ∀ x y, x ∈ Ioo (V.i : ℝ) (V.j + 1) → y ∈ heights V →
      (stage V.k).φ (x, y) ∈ Gle → x < U.i + ε := by
    rintro x y hx hy ⟨⟨x', y'⟩, hp, he⟩
    have := hinj (orect_subset_rect _ (hGles hp))
      (hboxV Ioo_subset_Icc_self (heights_subset_Icc V) ⟨hx, hy⟩) he
    simp only [Prod.mk.injEq] at this
    rw [← this.1]; exact hp.1.2
  have hVGR : ∀ x y, x ∈ Ioo (V.i : ℝ) (V.j + 1) → y ∈ heights V →
      (stage V.k).φ (x, y) ∈ Gri → U.j + 1 - ε < x := by
    rintro x y hx hy ⟨⟨x', y'⟩, hp, he⟩
    have := hinj (orect_subset_rect _ (hGris hp))
      (hboxV Ioo_subset_Icc_self (heights_subset_Icc V) ⟨hx, hy⟩) he
    simp only [Prod.mk.injEq] at this
    rw [← this.1]; exact hp.1.1
  have hUL : U.carrier ∩ Gle ⊆ A := by
    rintro w ⟨hwU, hwG⟩
    rw [hcU] at hwU
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwU
    exact TA x ⟨hx, by linarith [hx.1], hVGL x y (Ioo_subset_Ioo hVi' (by linarith) hx) hy hwG⟩ y hy
  have hUR : U.carrier ∩ Gri ⊆ B := by
    rintro w ⟨hwU, hwG⟩
    rw [hcU] at hwU
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwU
    exact TB x ⟨hx, hVGR x y (Ioo_subset_Ioo hVi' (by linarith) hx) hy hwG, by linarith [hx.2]⟩ y hy
  have hclos : ∀ {X G : Set E} {z : E}, z ∈ closure X → IsOpen G → z ∈ G →
      z ∈ closure (X ∩ G) := by
    intro X G z hz hG hzG
    rw [_root_.mem_closure_iff] at hz ⊢
    intro o ho hzo
    obtain ⟨w, ⟨hwo, hwG⟩, hwX⟩ := hz (o ∩ G) (ho.inter hG) ⟨hzo, hzG⟩
    exact ⟨w, hwo, hwX, hwG⟩
  refine ⟨?_, A ∪ (V.carrier ∩ Gle), B ∪ (V.carrier ∩ Gri), ?_, ?_,
    ⟨OA ∪ (interior V.links ∩ Gle), hOA.union (isOpen_interior.inter hGle), ?_⟩,
    ⟨OB ∪ (interior V.links ∩ Gri), hOB.union (isOpen_interior.inter hGri), ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨-, hzU⟩ hzE
    exact (ends_subset V hzE).2 (hUV hzU)
  · ext w
    constructor
    · rintro ⟨hwV, hwS⟩
      have hwV' := hwV
      rw [carrier_eq] at hwV'
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwV'
      by_cases hxl : x < U.i + ε
      · exact Or.inl (Or.inr ⟨hwV, ⟨(x, y), ⟨⟨by linarith [hx.1], hxl⟩,
          heights_subset_Ioo V hy⟩, rfl⟩⟩)
      by_cases hxr : U.j + 1 - ε < x
      · exact Or.inr (Or.inr ⟨hwV, ⟨(x, y), ⟨⟨hxr, by linarith [hx.2]⟩,
          heights_subset_Ioo V hy⟩, rfl⟩⟩)
      push Not at hxl hxr
      have hwU : (stage V.k).φ (x, y) ∈ U.carrier := by
        rw [hcU]; exact ⟨(x, y), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
      have : (stage V.k).φ (x, y) ∈ A ∪ B := by
        rw [← hAB]; exact ⟨hwU, fun h => hwS ⟨h, hwU⟩⟩
      rcases this with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rintro ((h | ⟨hwV, hwG⟩) | (h | ⟨hwV, hwG⟩))
      · exact ⟨hUV (hAU h).1, fun h' => (hAU h).2 h'.1⟩
      · refine ⟨hwV, fun h' => ?_⟩
        exact (hAU (hUL ⟨h'.2, hwG⟩)).2 h'.1
      · exact ⟨hUV (hBU h).1, fun h' => (hBU h).2 h'.1⟩
      · refine ⟨hwV, fun h' => ?_⟩
        exact (hBU (hUR ⟨h'.2, hwG⟩)).2 h'.1
  · rw [Set.disjoint_left]
    rintro w (hwA | ⟨hwV, hwL⟩) (hwB | ⟨hwV', hwR⟩)
    · exact Set.disjoint_left.1 hdisj hwA hwB
    · exact Set.disjoint_left.1 hdisj hwA (hUR ⟨(hAU hwA).1, hwR⟩)
    · exact Set.disjoint_left.1 hdisj (hUL ⟨(hBU hwB).1, hwL⟩) hwB
    · have hwV2 := hwV
      rw [carrier_eq] at hwV2
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwV2
      have h1 := hVGL x y hx hy hwL
      have h2 := hVGR x y hx hy hwR
      linarith
  · ext w
    constructor
    · rintro (h | ⟨hwV, hwG⟩)
      · rw [hA] at h; exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨hwV.1, Or.inr ⟨hwV.2, hwG⟩⟩
    · rintro ⟨hI, h | ⟨hint, hwG⟩⟩
      · left; rw [hA]; exact ⟨hI, h⟩
      · exact Or.inr ⟨⟨hI, hint⟩, hwG⟩
  · ext w
    constructor
    · rintro (h | ⟨hwV, hwG⟩)
      · rw [hB] at h; exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨hwV.1, Or.inr ⟨hwV.2, hwG⟩⟩
    · rintro ⟨hI, h | ⟨hint, hwG⟩⟩
      · left; rw [hB]; exact ⟨hI, h⟩
      · exact Or.inr ⟨⟨hI, hint⟩, hwG⟩
  · intro z hz
    have hz' := hz
    rw [end0_eq] at hz'
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz'
    rw [mem_singleton_iff] at hx
    subst hx
    refine closure_mono subset_union_right (hclos (ends_subset_closure V (Or.inl hz)) hGle ?_)
    exact ⟨_, ⟨⟨by linarith, by linarith⟩, heights_subset_Ioo V hy⟩, rfl⟩
  · intro z hz
    have hz' := hz
    rw [end1_eq] at hz'
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz'
    rw [mem_singleton_iff] at hx
    subst hx
    refine closure_mono subset_union_right (hclos (ends_subset_closure V (Or.inr hz)) hGri ?_)
    exact ⟨_, ⟨⟨by linarith, by linarith⟩, heights_subset_Ioo V hy⟩, rfl⟩
