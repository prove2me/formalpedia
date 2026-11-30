-- Prove2me | solution 1 for LinMatroidSecretary.Online.tbl_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:01:15.677778+00:00
-- url     : https://prove2.me/submissions/d7def789-32fc-447e-898f-fde759a22e61

import Mathlib
import Definitions.hex_4c.hex_88.Def_LinMatroidSecretary_Online_Algorithm
import Theorems.hex_ed.hex_d1.Thm_LinMatroidSecretary_Online_opt_facts

open LinMatroidSecretary.Online Finset

set_option linter.unusedSectionVars false

namespace TBLAux

variable {F : Type*} [Field F] {d : ℕ} {R : Type*} [Fintype R] [LinearOrder R]

theorem transport (v : R → Fin d → F) (k : ℕ) (Z : Finset R) (n : ℕ) (hZ : Z.card = n)
    (l : Fin n → Fin d → F) (hl : ∀ j, v (Z.orderEmbOfFin hZ j) = l j) :
    muSet v k Z = (tbl k n l).μ ∧
      ∀ j W, pSet v k Z (Z.orderEmbOfFin hZ j) W = (tbl k n l).p j W := by
  subst hZ
  have : l = sortedVecs v Z := funext fun j => (hl j).symm
  subst this
  refine ⟨rfl, fun j W => ?_⟩
  unfold pSet
  rw [dif_pos (Z.orderEmbOfFin_mem rfl j)]
  have : (Z.orderIsoOfFin rfl).symm ⟨Z.orderEmbOfFin rfl j, Z.orderEmbOfFin_mem rfl j⟩ = j := by
    rw [OrderIso.symm_apply_eq]; ext; simp
  rw [this]; rfl

theorem symm_emb (X : Finset R) (m : ℕ) (hm : X.card = m) (j : Fin m) :
    (X.orderIsoOfFin hm).symm ⟨X.orderEmbOfFin hm j, X.orderEmbOfFin_mem hm j⟩ = j := by
  rw [OrderIso.symm_apply_eq]; ext; simp

theorem memX (X : Finset R) (m : ℕ) (hm : X.card = m) {e : R} (he : e ∈ X) :
    ∃ j, X.orderEmbOfFin hm j = e := by
  have : e ∈ Set.range (X.orderEmbOfFin hm) := by rw [range_orderEmbOfFin]; exact he
  exact this

theorem sumX {M : Type*} [AddCommMonoid M] (X : Finset R) (m : ℕ) (hm : X.card = m)
    (f : R → M) : ∑ e ∈ X, f e = ∑ j : Fin m, f (X.orderEmbOfFin hm j) := by
  conv_lhs => rw [← X.image_orderEmbOfFin_univ hm]
  rw [sum_image (fun a _ b _ h => (X.orderEmbOfFin hm).injective h)]

theorem forallX (X : Finset R) (m : ℕ) (hm : X.card = m) (Q : R → Prop) :
    (∀ e ∈ X, Q e) ↔ ∀ j, Q (X.orderEmbOfFin hm j) := by
  constructor
  · intro h j; exact h _ (X.orderEmbOfFin_mem hm j)
  · intro h e he
    obtain ⟨j, rfl⟩ := memX X m hm he
    exact h j

theorem tbl_low (k m : ℕ) (l : Fin m → Fin d → F) (h : m ≤ k) :
    tbl k m l = ⟨Finsupp.single ⊥ 1, 0⟩ := by
  cases m with
  | zero => rfl
  | succ m => rw [tbl, if_pos h]

theorem tbl_high (k m : ℕ) (l : Fin (m + 1) → Fin d → F) (h : ¬ m + 1 ≤ k) :
    tbl k (m + 1) l =
      ⟨muY l Finset.univ (fun j => (tbl k m (l ∘ j.succAbove)).μ)
          (chooseP k (m + 1) l (fun j => (tbl k m (l ∘ j.succAbove)).μ)),
        chooseP k (m + 1) l (fun j => (tbl k m (l ∘ j.succAbove)).μ)⟩ := by
  rw [tbl, if_neg h]

theorem chooseP_spec (k m : ℕ) (l : Fin m → Fin d → F) (μ : Fin m → Dist F d) :
    ((∃ p, LPFeasible l univ k μ p ∧ ∀ j W, W ∉ (μ j).support → p j W = 0) →
      LPFeasible l univ k μ (chooseP k m l μ) ∧
        ∀ j W, W ∉ (μ j).support → chooseP k m l μ j W = 0) ∧
    ((∃ p, (LPFeasible l univ k μ p ∧ ∀ j W, W ∉ (μ j).support → p j W = 0) ∧
        ∀ j W, ∃ q : ℚ, p j W = (q : ℝ)) →
      ∀ j W, ∃ q : ℚ, chooseP k m l μ j W = (q : ℝ)) ∧
    (¬ (∃ p, LPFeasible l univ k μ p ∧ ∀ j W, W ∉ (μ j).support → p j W = 0) →
      chooseP k m l μ = 0) := by
  unfold chooseP
  simp only []
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · split_ifs with h1
    · exact (Classical.choose_spec h1).1
    · exact Classical.choose_spec h
  · rw [dif_pos h]; exact (Classical.choose_spec h).2
  · rw [dif_neg (fun h1 => h (let ⟨p, hp, _⟩ := h1; ⟨p, hp⟩)), dif_neg h]


theorem children (v : R → Fin d → F) (k : ℕ) (X : Finset R) (m : ℕ) (hm : X.card = m + 1)
    (j : Fin (m + 1)) :
    (tbl k m ((fun i => v (X.orderEmbOfFin hm i)) ∘ j.succAbove)).μ =
      muSet v k (X.erase (X.orderEmbOfFin hm j)) := by
  have hZ : (X.erase (X.orderEmbOfFin hm j)).card = m := by
    rw [card_erase_of_mem (X.orderEmbOfFin_mem hm j)]; omega
  have hf := orderEmbOfFin_unique hZ (f := fun i => X.orderEmbOfFin hm (j.succAbove i))
    (fun i => by
      refine mem_erase.2 ⟨fun h => Fin.succAbove_ne j i ((X.orderEmbOfFin hm).injective h),
        X.orderEmbOfFin_mem hm _⟩)
    ((X.orderEmbOfFin hm).strictMono.comp (Fin.strictMono_succAbove j))
  refine ((transport v k _ m hZ _ (fun i => ?_)).1).symm
  rw [← hf]; rfl

theorem expect_congr (μ : Dist F d) (f g : Submodule F (Fin d → F) → ℝ)
    (h : ∀ W ∈ μ.support, f W = g W) : LinMatroidSecretary.Online.expect μ f = LinMatroidSecretary.Online.expect μ g := by
  unfold LinMatroidSecretary.Online.expect Finsupp.sum
  exact sum_congr rfl (fun W hW => by simp only [h W hW])

theorem opt_transfer (v : R → Fin d → F) (X : Finset R) (m : ℕ) (hm : X.card = m) (j : Fin m) :
    j ∈ OPT F (fun i => v (X.orderEmbOfFin hm i)) univ ↔ X.orderEmbOfFin hm j ∈ OPT F v X := by
  rw [(opt_facts (F := F) (fun i => v (X.orderEmbOfFin hm i))).2.2.1,
    (opt_facts (F := F) v).2.2.1]
  have hs : (fun i => v (X.orderEmbOfFin hm i)) '' {q | q ∈ (univ : Finset (Fin m)) ∧ j < q} =
      v '' {q | q ∈ X ∧ X.orderEmbOfFin hm j < q} := by
    ext x
    constructor
    · rintro ⟨q, ⟨_, hq⟩, rfl⟩
      exact ⟨X.orderEmbOfFin hm q, ⟨X.orderEmbOfFin_mem hm q,
        (X.orderEmbOfFin hm).lt_iff_lt.2 hq⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
      obtain ⟨q, rfl⟩ := memX X m hm hy
      exact ⟨q, ⟨mem_univ _, (X.orderEmbOfFin hm).lt_iff_lt.1 hlt⟩, rfl⟩
  rw [hs]
  simp [X.orderEmbOfFin_mem hm j]

theorem opt_subset (v : R → Fin d → F) (X : Finset R) {e : R} (he : e ∈ OPT F v X) : e ∈ X :=
  (((opt_facts (F := F) v).2.2.1 X e).1 he).1

theorem span_transfer (v : R → Fin d → F) (X : Finset R) (m : ℕ) (hm : X.card = m) :
    spanOf (fun i => v (X.orderEmbOfFin hm i)) (univ : Finset (Fin m)) = spanOf v X := by
  unfold spanOf
  congr 1
  rw [coe_univ, Set.image_univ, ← X.range_orderEmbOfFin hm, ← Set.range_comp]
  rfl

theorem muY_transfer (v : R → Fin d → F) (X : Finset R) (m : ℕ) (hm : X.card = m)
    (μ : R → Dist F d) (P : R → Submodule F (Fin d → F) → ℝ)
    (P' : Fin m → Submodule F (Fin d → F) → ℝ)
    (hP : ∀ j W, P' j W = P (X.orderEmbOfFin hm j) W) :
    muY (fun i => v (X.orderEmbOfFin hm i)) univ (fun j => μ (X.orderEmbOfFin hm j)) P' =
      muY v X μ P := by
  unfold muY
  rw [sumX X m hm, card_univ, Fintype.card_fin, hm]
  simp only [hP]

theorem gp_transfer (v : R → Fin d → F) (k : ℕ) (X : Finset R) (m : ℕ) (hm : X.card = m)
    (μ : R → Dist F d) (P : R → Submodule F (Fin d → F) → ℝ)
    (P' : Fin m → Submodule F (Fin d → F) → ℝ)
    (hP : ∀ j, ∀ W ∈ (μ (X.orderEmbOfFin hm j)).support, P' j W = P (X.orderEmbOfFin hm j) W)
    (L : Submodule F (Fin d → F)) :
    gp (fun i => v (X.orderEmbOfFin hm i)) univ k (fun j => μ (X.orderEmbOfFin hm j)) P' L =
      gp v X k μ P L := by
  unfold gp
  rw [sumX X m hm, sumX X m hm, card_univ, Fintype.card_fin, hm]
  congr 1
  refine sum_congr rfl (fun j _ => expect_congr _ _ _ (fun W hW => ?_))
  rw [hP j W hW]; rfl

theorem lp_transfer (v : R → Fin d → F) (k : ℕ) (X : Finset R) (m : ℕ) (hm : X.card = m)
    (μ : R → Dist F d) (P : R → Submodule F (Fin d → F) → ℝ)
    (P' : Fin m → Submodule F (Fin d → F) → ℝ)
    (hP : ∀ j, ∀ W ∈ (μ (X.orderEmbOfFin hm j)).support, P' j W = P (X.orderEmbOfFin hm j) W) :
    LPFeasible (fun i => v (X.orderEmbOfFin hm i)) univ k (fun j => μ (X.orderEmbOfFin hm j)) P' ↔
      LPFeasible v X k μ P := by
  have hc : ((univ : Finset (Fin m)).card : ℝ) = (X.card : ℝ) := by
    rw [card_univ, Fintype.card_fin, hm]
  unfold LPFeasible InP
  rw [span_transfer v X m hm, hc]
  simp only [gp_transfer v k X m hm μ P P' hP]
  rw [forallX X m hm (fun e => ∀ W ∈ (μ e).support, 0 ≤ P e W ∧ P e W ≤ 1),
    forallX X m hm (fun e => ∀ W ∈ (μ e).support, (e ∉ OPT F v X ∨ v e ∈ W) → P e W = 0)]
  have h3 : (∀ e ∈ OPT F v X, LinMatroidSecretary.Online.expect (μ e) (P e) = (k : ℝ) / ((X.card : ℝ) - 1)) ↔
      ∀ j : Fin m, j ∈ OPT F (fun i => v (X.orderEmbOfFin hm i)) univ →
        LinMatroidSecretary.Online.expect (μ (X.orderEmbOfFin hm j)) (P' j) = (k : ℝ) / ((X.card : ℝ) - 1) := by
    constructor
    · intro h j hj
      rw [expect_congr _ _ _ (hP j)]
      exact h _ ((opt_transfer v X m hm j).1 hj)
    · intro h e he
      obtain ⟨j, rfl⟩ := memX X m hm (opt_subset v X he)
      rw [← expect_congr _ _ _ (hP j)]
      exact h j ((opt_transfer v X m hm j).2 he)
  rw [h3]
  have h1 : ∀ j, (∀ W ∈ (μ (X.orderEmbOfFin hm j)).support, 0 ≤ P' j W ∧ P' j W ≤ 1) ↔
      (∀ W ∈ (μ (X.orderEmbOfFin hm j)).support,
        0 ≤ P (X.orderEmbOfFin hm j) W ∧ P (X.orderEmbOfFin hm j) W ≤ 1) := by
    intro j
    exact forall₂_congr (fun W hW => by rw [hP j W hW])
  have h2 : ∀ j, (∀ W ∈ (μ (X.orderEmbOfFin hm j)).support,
      (j ∉ OPT F (fun i => v (X.orderEmbOfFin hm i)) univ ∨ v (X.orderEmbOfFin hm j) ∈ W) →
        P' j W = 0) ↔
      (∀ W ∈ (μ (X.orderEmbOfFin hm j)).support,
        (X.orderEmbOfFin hm j ∉ OPT F v X ∨ v (X.orderEmbOfFin hm j) ∈ W) →
          P (X.orderEmbOfFin hm j) W = 0) := by
    intro j
    exact forall₂_congr (fun W hW => by rw [hP j W hW, opt_transfer v X m hm j])
  simp only [mem_univ, true_implies, h1, h2]

end TBLAux

open TBLAux in
theorem solution {F : Type*} [Field F] {d : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (v : R → Fin d → F) (k : ℕ) (X : Finset R) :
    (X.card ≤ k → muSet v k X = Finsupp.single ⊥ 1 ∧ ∀ e W, pSet v k X e W = 0) ∧
    (k < X.card →
      muSet v k X = muY v X (fun e => muSet v k (X.erase e)) (pSet v k X) ∧
      (∀ e W, W ∉ (muSet v k (X.erase e)).support → pSet v k X e W = 0) ∧
      ((∃ p, LPFeasible v X k (fun e => muSet v k (X.erase e)) p) →
        LPFeasible v X k (fun e => muSet v k (X.erase e)) (pSet v k X)) ∧
      ((∃ p, LPFeasible v X k (fun e => muSet v k (X.erase e)) p ∧
          ∀ e W, ∃ q : ℚ, p e W = (q : ℝ)) →
        ∀ e W, ∃ q : ℚ, pSet v k X e W = (q : ℝ)) ∧
      (¬ (∃ p, LPFeasible v X k (fun e => muSet v k (X.erase e)) p) →
        ∀ e W, pSet v k X e W = 0)) := by
  have hout : ∀ e W, e ∉ X → pSet v k X e W = 0 := by
    intro e W he; unfold pSet; rw [dif_neg he]
  refine ⟨fun hX => ?_, fun hX => ?_⟩
  · obtain ⟨hμ, hp⟩ := transport v k X X.card rfl (fun i => v (X.orderEmbOfFin rfl i)) (fun _ => rfl)
    rw [tbl_low k _ _ hX] at hμ hp
    refine ⟨hμ, fun e W => ?_⟩
    by_cases he : e ∈ X
    · obtain ⟨j, rfl⟩ := memX X _ rfl he
      exact hp j W
    · exact hout e W he
  obtain ⟨m, hm⟩ : ∃ m, X.card = m + 1 := ⟨X.card - 1, by omega⟩
  set φ := X.orderEmbOfFin hm with hφ
  set l : Fin (m + 1) → Fin d → F := fun i => v (φ i) with hl
  obtain ⟨hμ, hp⟩ := transport v k X (m + 1) hm l (fun _ => rfl)
  rw [tbl_high k m l (by omega)] at hμ hp
  have hch : (fun j : Fin (m + 1) => (tbl k m (l ∘ j.succAbove)).μ) =
      fun j => muSet v k (X.erase (φ j)) := funext (fun j => children v k X m hm j)
  rw [hch] at hμ hp
  set μ : R → Dist F d := fun e => muSet v k (X.erase e) with hμdef
  set p' := chooseP k (m + 1) l (fun j => μ (φ j)) with hp'def
  obtain ⟨cs1, cs2, cs3⟩ := chooseP_spec k (m + 1) l (fun j => μ (φ j))
  -- R-feasible ↔ Fin-feasible with zeros off support
  have toFin : ∀ p, LPFeasible v X k μ p →
      ∃ q, (LPFeasible l univ k (fun j => μ (φ j)) q ∧
        ∀ j W, W ∉ (μ (φ j)).support → q j W = 0) ∧
        ∀ j W, q j W = if W ∈ (μ (φ j)).support then p (φ j) W else 0 := by
    intro p hp
    refine ⟨fun j W => if W ∈ (μ (φ j)).support then p (φ j) W else 0, ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · exact (lp_transfer v k X (m + 1) hm μ p _ (fun j W hW => if_pos hW)).2 hp
    · intro j W hW; exact if_neg hW
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ]
    exact muY_transfer v X (m + 1) hm μ (pSet v k X) p' (fun j W => (hp j W).symm)
  · intro e W hW
    by_cases he : e ∈ X
    · obtain ⟨j, rfl⟩ := memX X _ hm he
      rw [hp j W]
      by_cases hf : ∃ p, LPFeasible l univ k (fun j => μ (φ j)) p ∧
          ∀ j W, W ∉ (μ (φ j)).support → p j W = 0
      · exact (cs1 hf).2 j W hW
      · rw [hp'def, cs3 hf]; rfl
    · exact hout e W he
  · rintro ⟨p, hpf⟩
    obtain ⟨q, hq, -⟩ := toFin p hpf
    exact (lp_transfer v k X (m + 1) hm μ (pSet v k X) p'
      (fun j W _ => (hp j W).symm)).1 (cs1 ⟨q, hq⟩).1
  · rintro ⟨p, hpf, hrat⟩ e W
    by_cases he : e ∈ X
    · obtain ⟨j, rfl⟩ := memX X _ hm he
      rw [hp j W]
      obtain ⟨q, hq, hqd⟩ := toFin p hpf
      refine cs2 ⟨q, hq, fun j W => ?_⟩ j W
      rw [hqd]
      split_ifs
      · exact hrat _ _
      · exact ⟨0, by simp⟩
    · exact ⟨0, by rw [hout e W he]; simp⟩
  · intro hnf e W
    by_cases he : e ∈ X
    · obtain ⟨j, rfl⟩ := memX X _ hm he
      rw [hp j W]
      have hnf' : ¬ ∃ p, LPFeasible l univ k (fun j => μ (φ j)) p ∧
          ∀ j W, W ∉ (μ (φ j)).support → p j W = 0 := by
        rintro ⟨q, hq, -⟩
        apply hnf
        refine ⟨fun e W => if h : e ∈ X then q ((X.orderIsoOfFin hm).symm ⟨e, h⟩) W else 0, ?_⟩
        refine (lp_transfer v k X (m + 1) hm μ _ q (fun j W _ => ?_)).1 hq
        simp only [dif_pos (X.orderEmbOfFin_mem hm j)]
        rw [symm_emb X (m + 1) hm j]
      rw [hp'def, cs3 hnf']; rfl
    · exact hout e W he
