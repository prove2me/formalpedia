-- Prove2me | solution 1 for RecoveryStorage3SUM.Certified.claim_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:23.479448+00:00
-- url     : https://prove2.me/submissions/31768fab-d21b-45bf-acc5-263e4970bb79

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified
import Theorems.hex_84.hex_0a.Thm_RecoveryStorage3SUM_Adaptive_observation_4_5

set_option autoImplicit false

namespace RS3_Cert51

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified

/-- The square-defect sum over a superset dominates, with equality iff the subset contains every
pair whose sum differs from `c`. -/
theorem key (s t : Finset (ℤ × ℤ)) (c : ℤ) (h : t ⊆ s) :
    phiHat t c ≤ ∑ x ∈ s, (x.1 + x.2 - c) ^ 2 ∧
      (∑ x ∈ s, (x.1 + x.2 - c) ^ 2 = phiHat t c ↔ ∀ x ∈ s, x.1 + x.2 ≠ c → x ∈ t) := by
  have hs := Finset.sum_sdiff h (f := fun x : ℤ × ℤ => (x.1 + x.2 - c) ^ 2)
  have hnn : 0 ≤ ∑ x ∈ s \ t, (x.1 + x.2 - c) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  unfold phiHat
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq x hx hne
    by_contra hxt
    have h0 : ∑ x ∈ s \ t, (x.1 + x.2 - c) ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (x.1 + x.2 - c))).mp h0 x
      (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)
    exact hne (by nlinarith [sq_nonneg (x.1 + x.2 - c), pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp this])
  · intro hall
    have h0 : ∑ x ∈ s \ t, (x.1 + x.2 - c) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      obtain ⟨hxs, hxt⟩ := Finset.mem_sdiff.mp hx
      have : x.1 + x.2 = c := by
        by_contra hne; exact hxt (hall x hxs hne)
      rw [this, sub_self]; ring
    linarith

theorem out_sub {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p) :
    recoverOutput B R run inv cap (residue run.p c) ⊆ resClass A B run.p (residue run.p c) := by
  have hr : residue run.p c < run.p := by
    unfold residue
    have h1 := Int.emod_nonneg c (Int.ofNat_ne_zero.mpr hp.ne')
    have h2 := Int.emod_lt_of_pos c (show (0:ℤ) < (run.p : ℤ) by exact_mod_cast hp)
    omega
  intro x hx
  have := (observation_4_5 B R run inv cap (residue run.p c) hr).2 hx
  simp only [unmarkedClass, Finset.mem_filter] at this
  simp only [resClass, Finset.mem_filter]
  exact ⟨this.1, this.2.1⟩

theorem res_of_sum (p : ℕ) (x : ℤ × ℤ) (c : ℤ) (h : x.1 + x.2 = c) :
    residue p (x.1 + x.2) = residue p c := by rw [h]

theorem main {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p) :
    phiHat (recoverOutput B R run inv cap (residue run.p c)) c ≤ phi A B run.p c ∧
      (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c ↔
        ∀ x ∈ resClass A B run.p (residue run.p c), x.1 + x.2 ≠ c →
          x ∈ recoverOutput B R run inv cap (residue run.p c)) ∧
      (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c →
        ∀ A' B' : Finset ℤ, A' ⊆ A → B' ⊆ B →
          zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c =
            (countIn A' B' c : ℤ)) := by
  set r := residue run.p c with hrdef
  set out := recoverOutput B R run inv cap r with hout
  have hsub : out ⊆ resClass A B run.p r := out_sub B R run inv cap c hp
  obtain ⟨h1, h2⟩ := key (resClass A B run.p r) out c hsub
  refine ⟨h1, h2, ?_⟩
  intro hcert A' B' hA hB
  have hall := h2.mp hcert
  set F := (A' ×ˢ B').filter fun x => residue run.p (x.1 + x.2) = r with hF
  have hfil : out.filter (fun x => x ∈ A' ×ˢ B' ∧ x.1 + x.2 ≠ c) =
      F.filter (fun x => ¬ (x.1 + x.2 = c)) := by
    ext x
    simp only [Finset.mem_filter, hF]
    constructor
    · rintro ⟨hxo, hxab, hne⟩
      have := hsub hxo
      simp only [resClass, Finset.mem_filter] at this
      exact ⟨⟨hxab, this.2⟩, hne⟩
    · rintro ⟨⟨hxab, hres⟩, hne⟩
      refine ⟨hall x ?_ hne, hxab, hne⟩
      simp only [resClass, Finset.mem_filter, Finset.mem_product] at hxab ⊢
      exact ⟨⟨hA hxab.1, hB hxab.2⟩, hres⟩
  have hcnt : F.filter (fun x => x.1 + x.2 = c) = (A' ×ˢ B').filter (fun x => x.1 + x.2 = c) := by
    ext x
    simp only [Finset.mem_filter, hF]
    constructor
    · rintro ⟨⟨hx, _⟩, hs⟩; exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩; exact ⟨⟨hx, by rw [hrdef]; exact res_of_sum run.p x c hs⟩, hs⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F)
    (fun x : ℤ × ℤ => x.1 + x.2 = c)
  have hcong : congCount A' B' run.p r = F.card := rfl
  unfold zValue
  rw [← hrdef, hcong, hfil]
  unfold countIn
  rw [← hcnt]
  omega

end RS3_Cert51

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified in
theorem solution {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p) :
    phiHat (recoverOutput B R run inv cap (residue run.p c)) c ≤ phi A B run.p c ∧
      (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c ↔
        ∀ x ∈ resClass A B run.p (residue run.p c), x.1 + x.2 ≠ c →
          x ∈ recoverOutput B R run inv cap (residue run.p c)) ∧
      (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c →
        ∀ A' B' : Finset ℤ, A' ⊆ A → B' ⊆ B →
          zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c =
            (countIn A' B' c : ℤ)) :=
  RS3_Cert51.main B R run inv cap c hp
