-- Prove2me | solution 1 for ModLatSVP.chain_refinement
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:41:24.330025+00:00
-- url     : https://prove2.me/submissions/8aa71cb0-b005-42cf-b3f6-a5768f7cbab3

import Mathlib
import Definitions.hex_7e.hex_61.Def_ModLatSVP_IsChain

open ModLatSVP
open scoped SetRel

namespace P2M_86fc28d2

variable {K : Type*} [Field K] [NumberField K]

instance instFinIF : Finite (IntermediateField ℚ K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  exact Field.finite_intermediateField_of_exists_primitive_element ℚ K ⟨α, hα⟩

lemma finrank_lt {P N : IntermediateField ℚ K} (h : P < N) :
    Module.finrank ℚ P < Module.finrank ℚ N := by
  have hle := IntermediateField.finrank_le_of_le_right h.le
  rcases lt_or_eq_of_le hle with h' | h'
  · exact h'
  · exact absurd (IntermediateField.eq_of_le_of_finrank_eq h.le h') (ne_of_lt h)

/-- The refinement step relation: `(A,B)` means `B ⊊ A`, degree bounded by `s₀`, and `B` maximal in `A`. -/
def Rstep (s₀ : ℕ) : SetRel (IntermediateField ℚ K) (IntermediateField ℚ K) :=
  {p | p.2 < p.1 ∧ Module.finrank ℚ p.1 ≤ s₀ * Module.finrank ℚ p.2 ∧
       ∀ E : IntermediateField ℚ K, p.2 ≤ E → E ≤ p.1 → E = p.2 ∨ E = p.1}

lemma mem_Rstep {s₀ : ℕ} {A B : IntermediateField ℚ K} :
    (A, B) ∈ Rstep s₀ ↔ B < A ∧ Module.finrank ℚ A ≤ s₀ * Module.finrank ℚ B ∧
       ∀ E : IntermediateField ℚ K, B ≤ E → E ≤ A → E = B ∨ E = A := Iff.rfl

/-- Refine a single inclusion `M ≤ N` (with degree bound) into a maximal chain from `N` down to `M`. -/
lemma segment (s₀ : ℕ) : ∀ (n : ℕ) (N M : IntermediateField ℚ K),
    Module.finrank ℚ N = n → M ≤ N → Module.finrank ℚ N ≤ s₀ * Module.finrank ℚ M →
    ∃ p : RelSeries (Rstep s₀), p.head = N ∧ p.last = M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro N M hN hMN hbd
    rcases eq_or_lt_of_le hMN with heq | hlt
    · refine ⟨RelSeries.singleton (Rstep s₀) N, ?_, ?_⟩
      · exact RelSeries.head_singleton N
      · rw [RelSeries.last_singleton]; exact heq.symm
    · obtain ⟨P, hP⟩ := Set.Finite.exists_maximal
        (s := {E : IntermediateField ℚ K | M ≤ E ∧ E < N}) (Set.toFinite _) ⟨M, le_refl M, hlt⟩
      obtain ⟨⟨hMP, hPN⟩, hPmax⟩ := hP
      have hfp : Module.finrank ℚ P < n := hN ▸ finrank_lt hPN
      have hPbd : Module.finrank ℚ P ≤ s₀ * Module.finrank ℚ M := by
        calc Module.finrank ℚ P ≤ Module.finrank ℚ N := IntermediateField.finrank_le_of_le_right hPN.le
          _ ≤ s₀ * Module.finrank ℚ M := hbd
      obtain ⟨p', hp'head, hp'last⟩ := IH (Module.finrank ℚ P) hfp P M rfl hMP hPbd
      have hRNP : (N, P) ∈ Rstep s₀ := by
        rw [mem_Rstep]
        refine ⟨hPN, ?_, ?_⟩
        · calc Module.finrank ℚ N ≤ s₀ * Module.finrank ℚ M := hbd
            _ ≤ s₀ * Module.finrank ℚ P := Nat.mul_le_mul_left _ (IntermediateField.finrank_le_of_le_right hMP)
        · intro E hPE hEN
          rcases eq_or_lt_of_le hEN with h1 | h1
          · right; exact h1
          · left
            have hES : E ∈ {E : IntermediateField ℚ K | M ≤ E ∧ E < N} := ⟨le_trans hMP hPE, h1⟩
            exact le_antisymm (hPmax hES hPE) hPE
      refine ⟨p'.cons N (by rw [hp'head]; exact hRNP), ?_, ?_⟩
      · rw [RelSeries.head_cons]
      · rw [RelSeries.last_cons]; exact hp'last

/-- Glue the refined segments of a chain of length `h` into one maximal chain from `F 0` to `F h`. -/
lemma glue (s₀ : ℕ) : ∀ (h : ℕ) (F : ℕ → IntermediateField ℚ K),
    (∀ j < h, F (j+1) < F j ∧ Module.finrank ℚ (F j) ≤ s₀ * Module.finrank ℚ (F (j+1))) →
    ∃ p : RelSeries (Rstep s₀), p.head = F 0 ∧ p.last = F h := by
  intro h
  induction h with
  | zero =>
    intro F _
    exact ⟨RelSeries.singleton (Rstep s₀) (F 0), RelSeries.head_singleton _, RelSeries.last_singleton _⟩
  | succ h IH =>
    intro F hF
    obtain ⟨p, hphead, hplast⟩ := IH F (fun j hj => hF j (by omega))
    obtain ⟨hlt, hbd⟩ := hF h (by omega)
    obtain ⟨q, hqhead, hqlast⟩ :=
      segment s₀ (Module.finrank ℚ (F h)) (F h) (F (h+1)) rfl hlt.le hbd
    have hconnect : p.last = q.head := by rw [hplast, hqhead]
    refine ⟨p.smash q hconnect, ?_, ?_⟩
    · rw [RelSeries.head_smash]; exact hphead
    · rw [RelSeries.last_smash]; exact hqlast

/-- Convert a maximal chain (as a `RelSeries`) into the `(h', F')` data the goal asks for. -/
lemma toChain (s₀ d₀ : ℕ) (p : RelSeries (Rstep (K := K) s₀)) (Fh : IntermediateField ℚ K)
    (htop : p.head = ⊤) (hlast : p.last = Fh) (hd : Module.finrank ℚ Fh ≤ d₀) :
    ∃ (h' : ℕ) (F' : ℕ → IntermediateField ℚ K), IsChain K s₀ d₀ F' h' ∧ F' h' = Fh ∧
      ∀ j < h', ∀ E : IntermediateField ℚ K, F' (j + 1) ≤ E → E ≤ F' j →
        E = F' (j + 1) ∨ E = F' j := by
  let F' : ℕ → IntermediateField ℚ K :=
    fun n => if hn : n < p.length + 1 then p.toFun ⟨n, hn⟩ else Fh
  have hval : ∀ (n : ℕ) (hn : n < p.length + 1), F' n = p.toFun ⟨n, hn⟩ := fun n hn => dif_pos hn
  have hhead : F' 0 = p.head := by
    rw [hval 0 (Nat.succ_pos _)]
    simp only [RelSeries.head]
    congr 1
  have hlast' : F' p.length = p.last := by
    rw [hval p.length (Nat.lt_succ_self _)]
    simp only [RelSeries.last]
    congr 1
  have hstepmem : ∀ j, j < p.length → (F' j, F' (j+1)) ∈ Rstep s₀ := by
    intro j hj
    have hj1 : j < p.length + 1 := by omega
    have hj2 : j + 1 < p.length + 1 := by omega
    have hstep := p.step ⟨j, hj⟩
    have e1 : Fin.castSucc (⟨j, hj⟩ : Fin p.length) = ⟨j, hj1⟩ := by ext; simp
    have e2 : Fin.succ (⟨j, hj⟩ : Fin p.length) = ⟨j+1, hj2⟩ := by ext; simp
    rw [e1, e2] at hstep
    rw [hval j hj1, hval (j+1) hj2]
    exact hstep
  refine ⟨p.length, F', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hhead, htop]
  · intro j hj
    have hm := mem_Rstep.mp (hstepmem j hj)
    exact ⟨hm.1, hm.2.1⟩
  · rw [hlast', hlast]; exact hd
  · rw [hlast', hlast]
  · intro j hj E hE1 hE2
    have hm := mem_Rstep.mp (hstepmem j hj)
    exact hm.2.2 E hE1 hE2

end P2M_86fc28d2

theorem solution (K : Type*) [Field K] [NumberField K] (s₀ d₀ : ℕ) (h : ℕ)
    (F : ℕ → IntermediateField ℚ K) (hF : IsChain K s₀ d₀ F h) :
    ∃ (h' : ℕ) (F' : ℕ → IntermediateField ℚ K), IsChain K s₀ d₀ F' h' ∧ F' h' = F h ∧
      ∀ j < h', ∀ E : IntermediateField ℚ K, F' (j + 1) ≤ E → E ≤ F' j →
        E = F' (j + 1) ∨ E = F' j := by
  obtain ⟨hF0, hstep, hd⟩ := hF
  obtain ⟨p, hphead, hplast⟩ := P2M_86fc28d2.glue s₀ h F hstep
  have htop : p.head = ⊤ := by rw [hphead, hF0]
  exact P2M_86fc28d2.toChain s₀ d₀ p (F h) htop hplast hd
