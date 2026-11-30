-- Prove2me | solution 1 for Montgomery.exists_split_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:29:12.12284+00:00
-- url     : https://prove2.me/submissions/2940102e-cffa-44db-bf61-f71a507f08d3

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Theorems.hex_b7.hex_f8.Thm_Montgomery_splitValue_append
public import Theorems.hex_a6.hex_81.Thm_Montgomery_splitValue_neg
public import Theorems.hex_23.hex_62.Thm_Montgomery_SplitOK_append
public import Theorems.hex_9d.hex_4a.Thm_Montgomery_SignOK_append
public import Theorems.hex_57.hex_e0.Thm_Montgomery_SplitOK_neg
public import Theorems.hex_5e.hex_dd.Thm_Montgomery_SignOK_neg
public import Theorems.hex_08.hex_6f.Thm_Montgomery_SignOK_mono
public import Theorems.hex_d2.hex_44.Thm_Montgomery_card_nonzero_lt
public import Theorems.hex_47.hex_62.Thm_Montgomery_step_pos
public import Theorems.hex_1e.hex_a7.Thm_Montgomery_Dense_mono


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) :
    ∀ m : ℕ, ∀ (z : V → ℝ) (s : ℝ), #{u ∈ G.neighborFinset v | z u ≠ 0} ≤ m →
      (∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) →
      ∃ (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)),
        SplitOK G part v j 𝒜 ℬ ∧ SignOK j z 𝒜 ℬ ∧
          ∀ u, G.Adj v u → z u = splitValue j 𝒜 ℬ u := by
  intro m
  induction m with
  | zero =>
    intro z s hm _
    refine ⟨[], [], ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun u hu => ?_⟩
    have : z u = 0 := by
      by_contra h
      have hmem : u ∈ ({u ∈ G.neighborFinset v | z u ≠ 0} : Finset V) :=
        mem_filter.2 ⟨by simpa using hu, h⟩
      have := card_pos.2 ⟨u, hmem⟩
      omega
    simp [splitValue, this]
  | succ m ih =>
    intro z s hm hs
    by_cases hall : ∀ u, G.Adj v u → z u = 0
    · refine ⟨[], [], ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun u hu => ?_⟩
      simp [splitValue, hall u hu]
    push Not at hall
    obtain ⟨u₀, hu₀, hz₀⟩ := hall
    have hne : ({u ∈ G.neighborFinset v | z u ≠ 0} : Finset V).Nonempty :=
      ⟨u₀, mem_filter.2 ⟨by simpa using hu₀, hz₀⟩⟩
    obtain ⟨us, hus, hmin⟩ := exists_min_image _ (fun u => |z u|) hne
    obtain ⟨husN, husz⟩ := mem_filter.1 hus
    have husN' : G.Adj v us := by simpa using husN
    have hmin' : ∀ u, G.Adj v u → z u ≠ 0 → |z us| ≤ |z u| :=
      fun u hu hzu => hmin u (mem_filter.2 ⟨by simpa using hu, hzu⟩)
    rcases lt_or_gt_of_ne husz with hneg | hpos
    · -- a negative least correction: negate
      obtain ⟨z'', s'', 𝒜₀, ℬ₀, hOK₀, hS₀, hR, hz0, hsum'', hdec⟩ :=
        step_pos hG hv (fun u => -z u) (-s)
          (fun i hi => by rw [sum_neg_distrib, hs i hi]) husN' (by linarith)
          (fun u hu hzu => by
            simp only [abs_neg]
            exact hmin' u hu (neg_ne_zero.1 hzu))
      have hcount : #{u ∈ G.neighborFinset v | -z'' u ≠ 0} ≤ m := by
        have h1 := card_nonzero_lt hR husN' (neg_ne_zero.2 husz) hz0
        simp only [neg_ne_zero] at h1 ⊢
        omega
      obtain ⟨𝒜', ℬ', hOK', hS', hval'⟩ :=
        ih (fun u => -z'' u) (-s'') hcount (fun i hi => by rw [sum_neg_distrib, hsum'' i hi])
      have hR' : ∀ u, -z'' u = 0 ∨ 0 < -z'' u * z u := by
        intro u
        rcases hR u with h | h
        · left
          rw [h, neg_zero]
        · right
          linarith [show -z'' u * z u = z'' u * -z u by ring]
      refine ⟨negA 𝒜₀ ++ 𝒜', negB ℬ₀ ++ ℬ', hOK₀.neg.append hOK', hS₀.neg.append (hS'.mono hR'),
        fun u hu => ?_⟩
      rw [splitValue_append, splitValue_neg, ← hval' u hu]
      have := hdec u
      linarith
    · obtain ⟨z', s', 𝒜₀, ℬ₀, hOK₀, hS₀, hR, hz0, hsum', hdec⟩ :=
        step_pos hG hv z s hs husN' hpos hmin'
      have hcount : #{u ∈ G.neighborFinset v | z' u ≠ 0} ≤ m := by
        have := card_nonzero_lt hR husN' husz hz0
        omega
      obtain ⟨𝒜', ℬ', hOK', hS', hval'⟩ := ih z' s' hcount hsum'
      refine ⟨𝒜₀ ++ 𝒜', ℬ₀ ++ ℬ', hOK₀.append hOK', hS₀.append (hS'.mono hR), fun u hu => ?_⟩
      rw [splitValue_append, ← hval' u hu]
      exact hdec u
end Montgomery
