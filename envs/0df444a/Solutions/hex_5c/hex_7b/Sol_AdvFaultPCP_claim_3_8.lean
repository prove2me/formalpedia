-- Prove2me | solution 1 for AdvFaultPCP.claim_3_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:30:39.115915+00:00
-- url     : https://prove2.me/submissions/7d9aea26-8052-4ed8-a503-9f7ddd380cba

import Definitions.hex_26.hex_19.Def_PrivPCP_tensorCode
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_b4.hex_5d.Def_AdvFaultPCP_Closure

set_option autoImplicit false

open AdvFaultPCP

open Classical

theorem solution {F : Type} [Field F] [Fintype F] (u n : ℕ)
    (C : Fin u → Submodule F (Fin n → F)) (lamDec : ℝ)
    (Dec : Fin u → (Fin n → F) → (Fin n → F))
    (hDec : ∀ (i : Fin u) (w : Fin n → F), ∀ c' ∈ C i, (wt (w - c') : ℝ) < lamDec → Dec i w = c')
    (c : (Fin u → Fin n) → F) (hc : c ∈ PrivPCP.tensorCode (Ω := fun _ : Fin u => Fin n) C)
    (Fhat : Finset (Fin u → Fin n)) (z : ℕ → (Fin u → Fin n) → F)
    (hz : ∀ (i : Fin u) (j : Fin u → Fin n), Disjoint Fhat (line (n := fun _ => n) i j) →
      lineRestrict (n := fun _ => n) (z (i.val + 1)) i j =
        Dec i (lineRestrict (n := fun _ => n) (z i.val) i j)) :
    ∀ i, i ≤ u →
      suppFin (z i - c) ⊆ Sset lamDec Fhat (suppFin (z 0 - c)) i := by
  -- every column restriction of the tensor codeword `c` is a codeword
  have hcl : ∀ (i : Fin u) (b : Fin u → Fin n), lineRestrict (n := fun _ => n) c i b ∈ C i := by
    intro i b
    have h1 := (Submodule.mem_iInf _).mp hc i
    have h2 := (Submodule.mem_iInf _).mp h1 b
    rw [Submodule.mem_comap] at h2
    exact h2
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Sset]
    exact subset_refl _
  | succ k ih =>
    intro hk
    have hk' : k < u := by omega
    intro p hp
    simp only [Sset, hk', dif_pos, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    obtain ⟨hlt, hne⟩ := hcon
    set L := line (n := fun _ => n) (⟨k, hk'⟩ : Fin u) p with hL
    have hdisj : Disjoint Fhat L := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact hne
    have hzk := hz ⟨k, hk'⟩ p hdisj
    -- the residual error on the column is smaller than the decoding radius
    have hwt_le : wt (lineRestrict (n := fun _ => n) (z k) ⟨k, hk'⟩ p -
        lineRestrict (n := fun _ => n) c ⟨k, hk'⟩ p) ≤
        (Sset lamDec Fhat (suppFin (z 0 - c)) k ∩ L).card := by
      unfold wt
      apply Finset.card_le_card_of_injOn (fun a => Function.update p (⟨k, hk'⟩ : Fin u) a)
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
        simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe]
        refine ⟨ih (by omega) ?_, ?_⟩
        · simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply]
          simpa [lineRestrict] using ha
        · simp only [hL, line, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨a, rfl⟩
      · intro a _ b _ hab
        exact Function.update_injective p (⟨k, hk'⟩ : Fin u) hab
    have hwt : (wt (lineRestrict (n := fun _ => n) (z k) ⟨k, hk'⟩ p -
        lineRestrict (n := fun _ => n) c ⟨k, hk'⟩ p) : ℝ) < lamDec :=
      lt_of_le_of_lt (by exact_mod_cast hwt_le) hlt
    have hdec := hDec ⟨k, hk'⟩ _ _ (hcl _ _) hwt
    have hval := congrFun hzk (p ⟨k, hk'⟩)
    simp only at hval
    rw [hdec] at hval
    simp only [lineRestrict, Function.update_eq_self] at hval
    simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hp
    exact hp (sub_eq_zero.mpr hval)
