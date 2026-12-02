-- Prove2me | solution 1 for GreedNorm.lemma_3_12_feasibility
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:50.07306+00:00
-- url     : https://prove2.me/submissions/7217d776-03fe-472f-808c-9c1ab26c0687

import Definitions.hex_13.hex_98.Def_GreedNorm_IsThreshold
import Definitions.hex_a5.hex_c1.Def_GreedNorm_IsValidConf
import Definitions.hex_53.hex_fa.Def_GreedNorm_IsTBoundedConf

set_option autoImplicit false

open GreedNorm

theorem solution {U : Type} [Fintype U] [DecidableEq U] {m : ℕ}
    (ε : ℝ) (hε : 0 < ε) (t : ℕ → ℝ) (ht : IsThreshold m ε t)
    (load : Fin m → Finset U → ℝ)
    (A : Finset (Fin m × Finset U)) (hA : IsValidConf A) (hAt : IsTBoundedConf ε load t A)
    (i : Fin m) (S : Finset U) (hiS : (i, S) ∉ A) :
    (IsValidConf (insert (i, S) A) ↔ ∀ c ∈ A, c.1 ≠ i) ∧
      ∃ ℓs ∈ POS m ε, (A.filter (fun c => t ℓs < load c.1 c.2)).card = ℓs - 1 ∧
        (∀ ℓ ∈ POS m ε, (A.filter (fun c => t ℓ < load c.1 c.2)).card = ℓ - 1 → ℓ ≤ ℓs) ∧
        (IsValidConf (insert (i, S) A) ∧ IsTBoundedConf ε load t (insert (i, S) A) ↔
          (∀ c ∈ A, c.1 ≠ i) ∧ load i S ≤ t ℓs) := by
  classical
  have hvalid : IsValidConf (insert (i, S) A) ↔ ∀ c ∈ A, c.1 ≠ i := by
    constructor
    · intro h c hc hci
      have hcpos : 0 < (A.filter (fun d => d.1 = i)).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hci⟩⟩
      have hnew : ((insert (i, S) A).filter (fun d => d.1 = i)).card ≤ 1 := h i
      have hnot : (i, S) ∉ A.filter (fun d => d.1 = i) := by
        intro hmem
        exact hiS (Finset.mem_filter.mp hmem).1
      have hfilter : (insert (i, S) A).filter (fun d => d.1 = i) =
          insert (i, S) (A.filter (fun d => d.1 = i)) := by
        simp [Finset.filter_insert]
      rw [hfilter, Finset.card_insert_of_notMem hnot] at hnew
      omega
    · intro hall j
      by_cases hji : j = i
      · subst j
        have hempty : A.filter (fun c => c.1 = i) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hcA, hci⟩ := Finset.mem_filter.mp hc
          exact hall c hcA hci
        simp [Finset.filter_insert, hempty]
      · simpa [Finset.filter_insert, Ne.symm hji] using hA j
  have hm : 1 ≤ m := by
    have hi := i.isLt
    omega
  have hone : 1 ∈ POS m ε := by
    simp only [POS, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨0, ?_⟩⟩
    simpa using Nat.min_eq_left hm
  let D : Finset ℕ := (POS m ε).filter
    (fun ℓ => (A.filter (fun c => t ℓ < load c.1 c.2)).card = ℓ - 1)
  have hD : D.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨hone, ?_⟩⟩
    have h := hAt 1 hone
    omega
  let ℓs := D.max' hD
  have hmem : ℓs ∈ D := Finset.max'_mem D hD
  obtain ⟨hℓs, htight⟩ := Finset.mem_filter.mp hmem
  have hmax : ∀ ℓ ∈ POS m ε,
      (A.filter (fun c => t ℓ < load c.1 c.2)).card = ℓ - 1 → ℓ ≤ ℓs := by
    intro ℓ hℓ hcount
    exact Finset.le_max' D ℓ (Finset.mem_filter.mpr ⟨hℓ, hcount⟩)
  have hbound : IsTBoundedConf ε load t (insert (i, S) A) ↔ load i S ≤ t ℓs := by
    constructor
    · intro h
      by_contra hnot
      have hlt : t ℓs < load i S := lt_of_not_ge hnot
      have hnew := h ℓs hℓs
      simp [Finset.filter_insert, hlt, hiS] at hnew
      omega
    · intro hload ℓ hℓ
      by_cases horder : ℓ ≤ ℓs
      · have hloadℓ : load i S ≤ t ℓ :=
          hload.trans (ht.2 ℓ hℓ ℓs hℓs horder)
        have hnot : ¬t ℓ < load i S := not_lt.mpr hloadℓ
        simpa [Finset.filter_insert, hnot] using hAt ℓ hℓ
      · have hneq : (A.filter (fun c => t ℓ < load c.1 c.2)).card ≠ ℓ - 1 := by
          intro heq
          exact horder (hmax ℓ hℓ heq)
        have hold := hAt ℓ hℓ
        by_cases hlt : t ℓ < load i S
        · simp [Finset.filter_insert, hlt, hiS]
          omega
        · simpa [Finset.filter_insert, hlt] using hold
  refine ⟨hvalid, ℓs, hℓs, htight, hmax, ?_⟩
  exact and_congr hvalid hbound
