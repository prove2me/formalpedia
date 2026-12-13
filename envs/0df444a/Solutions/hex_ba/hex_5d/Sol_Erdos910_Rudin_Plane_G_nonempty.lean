-- Prove2me | solution 1 for Erdos910.Rudin.Plane.G_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:06.422714+00:00
-- url     : https://prove2.me/submissions/2c223ef8-8204-4591-bc38-2387ef29f6b4

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart
import Theorems.hex_07.hex_5e.Thm_Erdos910_Rudin_Plane_eq_of_mem_interior_link
import Theorems.hex_dd.hex_2b.Thm_Erdos910_Rudin_Plane_bad_interior
import Theorems.hex_24.hex_44.Thm_Erdos910_Rudin_Plane_mem_G_of_ends
import Theorems.hex_ff.hex_09.Thm_Erdos910_Rudin_Plane_exists_lane_link

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

end RudinSeq

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem pt_not_mem_link (k : ℕ) (r : Fin 3) {l : ℕ} (h1 : 1 ≤ l) (hm : l ≠ (stage k).m)
    (hL : l + 1 < (stage k).L) : pt (base planeHomeomorph) r ∉ (Q.Γ k).link l := by
  intro hz
  have hmL := (stage k).lt
  rcases bad_interior k r with h | h | h
  · have := eq_of_mem_interior_link (by omega) (by omega) h hz; omega
  · have := eq_of_mem_interior_link (by omega) (by omega) h hz; omega
  · have := eq_of_mem_interior_link (by omega) (by omega) h hz; omega

/-- A block of links in the right run of a chain is a section. -/
def mkSection (k i j : ℕ) (hi : (stage k).m < i) (hij : i ≤ j) (hj : j + 1 < (stage k).L) :
    Section Q where
  k := k
  i := i
  j := j
  one_le_i := by omega
  i_le_j := hij
  j_lt := hj
  nobad l hl1 hl2 :=
    ⟨pt_not_mem_link k 0 (by omega) (by omega) (by omega),
      pt_not_mem_link k 1 (by omega) (by omega) (by omega),
      pt_not_mem_link k 2 (by omega) (by omega) (by omega)⟩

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
theorem solution {S : Set E} (hS : IsSeparator Q.I S) : (Q.G S).Nonempty := by
  obtain ⟨hSc, -, O₁, O₂, hO₁, hO₂, hd, hcov, ⟨p, ⟨hpI, hpS⟩, hpO⟩, ⟨q, ⟨hqI, hqS⟩, hqO⟩⟩ := hS
  obtain ⟨δp, hδp, hbp⟩ := Metric.isOpen_iff.1 (hO₁.inter hSc.isOpen_compl) p ⟨hpO, hpS⟩
  obtain ⟨δq, hδq, hbq⟩ := Metric.isOpen_iff.1 (hO₂.inter hSc.isOpen_compl) q ⟨hqO, hqS⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδp hδq)
  have hsmall : ∀ {z : E} {ℓ : ℕ}, ℓ < (Q.Γ n).len → z ∈ (Q.Γ n).link ℓ →
      (Q.Γ n).link ℓ ⊆ ball z (min δp δq) := fun hℓ hz w hw => by
    rw [mem_ball]
    exact lt_of_le_of_lt (dist_le_diam_of_mem ((Q.Γ n).isCompact_link hℓ).isBounded hw hz)
      (lt_trans (Q.diam_lt n _ hℓ) hn)
  obtain ⟨ℓp, hℓp, hpℓ⟩ := mem_iUnion₂.1 (mem_iInter.1 hpI n)
  obtain ⟨ℓq, hℓq, hqℓ⟩ := mem_iUnion₂.1 (mem_iInter.1 hqI n)
  have hLp : (Q.Γ n).link ℓp ⊆ O₁ \ S := fun w hw =>
    hbp (ball_subset_ball (min_le_left _ _) (hsmall hℓp hpℓ hw))
  have hLq : (Q.Γ n).link ℓq ⊆ O₂ \ S := fun w hw =>
    hbq (ball_subset_ball (min_le_right _ _) (hsmall hℓq hqℓ hw))
  have hne : ℓp ≠ ℓq := by
    rintro rfl
    exact Set.disjoint_left.1 hd (hLp hqℓ).1 hqO
  obtain ⟨Ap, hAp1, hAp2, hAp3, hAp4, hAp5⟩ := exists_lane_link n ℓp hℓp
  obtain ⟨Aq, hAq1, hAq2, hAq3, hAq4, hAq5⟩ := exists_lane_link n ℓq hℓq
  have hN := (nums_spec (base planeHomeomorph) (n + 1)).1.six_le
  generalize numN (base planeHomeomorph) (n + 1) = N at hAp4 hAp5 hAq4 hAq5 hN
  generalize numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) = T
    at hAp4 hAp5 hAq4 hAq5
  -- a section between two lane links whose links lie in the two sides
  have build : ∀ {A B : ℕ} {P₁ P₂ : Set E}, IsOpen P₁ → IsOpen P₂ → Disjoint P₁ P₂ →
      Q.I \ S ⊆ P₁ ∪ P₂ → (stage (n + 1)).m + 1 ≤ A → A + 2 ≤ B → B < (stage (n + 1)).L →
      (Q.Γ (n + 1)).link A ⊆ P₁ \ S → (Q.Γ (n + 1)).link B ⊆ P₂ \ S → (Q.G S).Nonempty := by
    intro A B P₁ P₂ hP₁ hP₂ hP hPc hA hAB hB hlA hlB
    refine ⟨mkSection (n + 1) (A + 1) (B - 1) (by omega) (by omega) (by omega),
      mem_G_of_ends hSc hP₁ hP₂ hP hPc (fun z hz => hlA ?_) (fun z hz => hlB ?_)⟩
    · have := hz.2
      simpa [mkSection] using this
    · have := hz.2
      have hB1 : B - 1 + 1 = B := by omega
      simpa [mkSection, hB1] using this
  rcases lt_or_gt_of_ne hne with h | h
  · -- `ℓp < ℓq`, so the lane link of `q` comes first
    have := Nat.mul_le_mul_right N (show ℓp + 1 ≤ ℓq by omega)
    simp only [Nat.succ_mul] at this
    exact build hO₂ hO₁ hd.symm (by rw [union_comm]; exact hcov) hAq1 (by omega) hAp2
      (hAq3.trans hLq) (hAp3.trans hLp)
  · have := Nat.mul_le_mul_right N (show ℓq + 1 ≤ ℓp by omega)
    simp only [Nat.succ_mul] at this
    exact build hO₁ hO₂ hd hcov hAp1 (by omega) hAq2 (hAp3.trans hLp) (hAq3.trans hLq)
