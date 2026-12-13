-- Prove2me | solution 1 for Erdos910.Rudin.Plane.mem_TT
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:37:10.99518+00:00
-- url     : https://prove2.me/submissions/99b6d8a4-a331-45fb-8ea0-68e9430c4f6d

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_c4.hex_0c.Thm_Erdos910_Rudin_Plane_leaf_order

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

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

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

theorem heights_nonempty : (heights U).Nonempty := by
  obtain ⟨q, hqI, hql⟩ := Q.I_inter_link_nonempty U.k (i := U.i) (by
    show U.i < (stage U.k).L; have := U.i_le_j; have : U.j + 1 < (stage U.k).L := U.j_lt; omega)
  have hql' : q ∈ U.links := mem_iUnion₂.2 ⟨U.i, ⟨le_rfl, U.i_le_j⟩, hql⟩
  obtain ⟨⟨x, y⟩, hp, -⟩ := (I_inter_links U ▸ ⟨hqI, hql'⟩ :
    q ∈ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U))
  exact ⟨y, hp.2⟩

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

section tools

variable {U : Section Q}

theorem RelOpen.exists_open {C : Set ℝ} (hC : RelOpen U C) :
    ∃ O : Set ℝ, IsOpen O ∧ C = heights U ∩ O := by
  choose! ε hε hεC using hC.2
  refine ⟨⋃ y ∈ C, Ioo (y - ε y) (y + ε y), isOpen_biUnion fun _ _ => isOpen_Ioo,
    Subset.antisymm (fun y hy => ⟨hC.1 hy, mem_biUnion hy ⟨by linarith [hε y hy],
      by linarith [hε y hy]⟩⟩) ?_⟩
  rintro y' ⟨hy'H, hy'O⟩
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 hy'O
  exact hεC y hy y' hy'H (by rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2])

end tools

section pbox

variable {U : Section Q}

end pbox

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

theorem isCompact_rect_prime (L : ℕ) : IsCompact (rect L) := isCompact_Icc.prod isCompact_Icc

set_option linter.unusedSectionVars false

section final

variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}

variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem PD_le : closure (PD U r f) ⊆ {p | p.1 ≤ U.j + 1 - r} := by
  refine closure_minimal ?_ (isClosed_le continuous_fst continuous_const)
  rintro ⟨x, y⟩ ⟨-, h | ⟨n, β, hβ, hx, -⟩⟩
  · have := (hI 0).cover
    obtain ⟨y₀, hy₀⟩ := heights_nonempty U
    obtain ⟨β, hβ, -⟩ := (hI 0).cover y₀ hy₀
    have := (hI 0).ok β hβ
    show x ≤ _
    linarith [(hI 0).lo β hβ, (hI 0).hi β hβ, this.2.1]
  · show x ≤ _
    linarith [(hI n).hi β hβ, ((hI n).ok β hβ).2.1]

theorem PD_sub : closure (PD U r f) ⊆ Islice (base planeHomeomorph) (U.k + 1) :=
  closure_minimal (fun _ h => h.1) (isClosed_Islice _ _)

theorem closure_D : closure ((stage U.k).φ '' PD U r f) ⊆
    (stage U.k).φ '' closure (PD U r f) := by
  have hsub := (PD_sub hr hI hR).trans (Islice_subset_rect (base planeHomeomorph) (U.k + 1))
  refine closure_minimal (image_mono subset_closure) ?_
  exact (((isCompact_rect_prime _).of_isClosed_subset isClosed_closure hsub).image_of_continuousOn
    ((stage U.k).emb.cont.mono hsub)).isClosed

end final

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
set_option linter.unusedSectionVars false
variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}
variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR
theorem solution {z : E} (hz : z ∈ TT U r f) :
    ∃ x y, z = (stage U.k).φ (x, y) ∧ (U.i : ℝ) + r ≤ x ∧ x ≤ U.j + 1 - r ∧
      y ∈ heights U ∧ ∀ n, ∀ Z ∈ (f n).L, y ∈ Z.C → Z.a ≤ x ∧ x ≤ Z.b := by
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := closure_D hr hI hR hz.1
  have hpD : (x, y) ∉ PD U r f := fun h => hz.2 ⟨_, h, rfl⟩
  have hpI := PD_sub hr hI hR hp
  have hxle : x ≤ U.j + 1 - r := PD_le hr hI hR hp
  have hxge : (U.i : ℝ) + r ≤ x := by
    by_contra h; push Not at h; exact hpD ⟨hpI, Or.inl h⟩
  have hyH : y ∈ heights U := (mem_Islice_iff U (x := x) ⟨by linarith, by linarith⟩).1 hpI
  refine ⟨x, y, rfl, hxge, hxle, hyH, fun n Z hZ hyZ => ⟨?_, ?_⟩⟩
  · by_contra h; push Not at h; exact hpD ⟨hpI, Or.inr ⟨n, Z, hZ, h, hyZ⟩⟩
  · by_contra h
    push Not at h
    obtain ⟨OZ, hOZ, hCZ⟩ := ((hI n).ok Z hZ).2.2.2.exists_open
    have hyO : y ∈ OZ := by rw [hCZ] at hyZ; exact hyZ.2
    obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hq⟩ := _root_.mem_closure_iff.1 hp
      ({q | Z.b < q.1} ∩ Prod.snd ⁻¹' OZ)
      ((isOpen_lt continuous_const continuous_fst).inter (hOZ.preimage continuous_snd)) ⟨h, hyO⟩
    simp only [mem_ofPred_eq, mem_preimage] at hx' hy'
    rcases hq.2 with h' | ⟨n', β, hβ, hxβ, hyβ⟩
    · linarith [(hI n).lo Z hZ, ((hI n).ok Z hZ).2.1]
    · have hy'Z : y' ∈ Z.C := by
        rw [hCZ]; exact ⟨((hI n').ok β hβ).2.2.2.1 hyβ, hy'⟩
      have := leaf_order hr hI hR hβ hZ hyβ hy'Z
      simp only at hxβ
      linarith
