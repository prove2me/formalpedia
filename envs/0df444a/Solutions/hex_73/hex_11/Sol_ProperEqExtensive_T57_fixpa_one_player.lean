-- Prove2me | solution 1 for ProperEqExtensive.T57.fixpa_one_player
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:29:51.505044+00:00
-- url     : https://prove2.me/submissions/dcadf92e-6b42-422b-a57a-310fbc8bda6f

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_63.hex_a8.Thm_ProperEqExtensive_L56_one_player_effective
import Theorems.hex_fe.hex_9a.Thm_ProperEqExtensive_T57_nearPE_total
import Theorems.hex_20.hex_70.Thm_ProperEqExtensive_FX_machine
import Theorems.hex_b1.hex_ed.Thm_ProperEqExtensive_FX_extract
import Theorems.hex_34.hex_3c.Thm_ProperEqExtensive_Sec2_profDist_triangle

namespace ProperEqExtensive.FX1
open ProperEqExtensive

theorem cor_bits_shape (n : ℕ) : (n = 0 ∧ Nat.bits n = []) ∨
    (∃ k, n = 2 * k + 1 ∧ Nat.bits n = true :: Nat.bits k) ∨
    (∃ k, k ≠ 0 ∧ n = 2 * k ∧ Nat.bits n = false :: Nat.bits k) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · by_cases hk : k = 0
    · subst hk; left; simp
    · right; right; exact ⟨k, hk, rfl, Nat.bit0_bits k hk⟩
  · right; left; exact ⟨k, rfl, Nat.bit1_bits k⟩

theorem cor_bits_inj : ∀ n m : ℕ, Nat.bits n = Nat.bits m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    rcases cor_bits_shape n with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, hk, h1, h2⟩ <;>
    rcases cor_bits_shape m with ⟨g1, g2⟩ | ⟨j, g1, g2⟩ | ⟨j, hj, g1, g2⟩ <;>
    rw [h2, g2] at h <;> simp at h
    · omega
    · have := ih k (by omega) j h; omega
    · have := ih k (by omega) j h; omega

theorem cor_pairs_pf : ∀ (l l' : List Bool) (r r' : List Bool),
    l.flatMap (fun b => [true, b]) ++ [false] ++ r = l'.flatMap (fun b => [true, b]) ++ [false] ++ r' →
    l = l' ∧ r = r' := by
  intro l
  induction l with
  | nil => intro l' r r' h; cases l' <;> simp_all
  | cons a l ih =>
    intro l' r r' h
    cases l' with
    | nil => simp at h
    | cons b l' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hab, h⟩ := h
      have := ih l' r r' (by simpa [List.append_assoc] using h)
      exact ⟨by rw [hab, this.1], this.2⟩

theorem cor_encNat_pf (n m : ℕ) (r r' : List Bool) (h : encNat n ++ r = encNat m ++ r') :
    n = m ∧ r = r' := by
  unfold encNat at h
  have := cor_pairs_pf _ _ r r' h
  exact ⟨cor_bits_inj _ _ this.1, this.2⟩

theorem cor_encInt_pf (n m : ℤ) (r r' : List Bool) (h : encInt n ++ r = encInt m ++ r') :
    n = m ∧ r = r' := by
  unfold encInt at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hs, h⟩ := h
  have := cor_encNat_pf _ _ r r' h
  refine ⟨?_, this.2⟩
  have h1 := this.1
  rcases Int.natAbs_eq_natAbs_iff.mp h1 with h2 | h2
  · exact h2
  · by_cases hn : n < 0 <;> by_cases hm : m < 0 <;> simp [hn, hm] at hs <;> omega

theorem cor_encRat_pf (p q : ℚ) (r r' : List Bool) (h : encRat p ++ r = encRat q ++ r') :
    p = q ∧ r = r' := by
  unfold encRat at h
  simp only [List.append_assoc] at h
  have h1 := cor_encInt_pf _ _ _ _ h
  have h2 := cor_encNat_pf _ _ _ _ h1.2
  exact ⟨Rat.ext h1.1 h2.1, h2.2⟩


def CorPF {α : Type} (e : α → List Bool) : Prop := ∀ a b r r', e a ++ r = e b ++ r' → a = b ∧ r = r'

theorem cor_encList_pf {α : Type} (e : α → List Bool) (he : CorPF e) : CorPF (encList e) := by
  intro l
  induction l with
  | nil =>
    intro l' r r' h
    cases l' with
    | nil => simpa [encList] using h
    | cons b l' => simp [encList] at h
  | cons a l ih =>
    intro l' r r' h
    cases l' with
    | nil => simp [encList] at h
    | cons b l' =>
      simp only [encList, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      have h1 := he a b _ _ h
      have h2 := ih l' r r' (by simpa [encList, List.append_assoc] using h1.2)
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

theorem cor_encNat_PF : CorPF encNat := fun a b r r' h => cor_encNat_pf a b r r' h
theorem cor_encRat_PF : CorPF encRat := fun a b r r' h => cor_encRat_pf a b r r' h

theorem cor_encRatVec_pf {n : ℕ} : CorPF (fun x : Fin n → ℚ => encRatVec x) := by
  intro a b r r' h
  have := cor_encList_pf encRat cor_encRat_PF _ _ r r' h
  exact ⟨List.ofFn_injective this.1, this.2⟩

theorem cor_encGate_pf : CorPF encGate := by
  intro a b r r' h
  cases a <;> cases b <;> simp only [encGate, List.append_assoc] at h <;>
    obtain ⟨h0, h⟩ := cor_encNat_pf _ _ _ _ h <;> (try (exact absurd h0 (by decide)))
  · obtain ⟨e1, e2⟩ := cor_encNat_pf _ _ _ _ h; exact ⟨by rw [e1], e2⟩
  · obtain ⟨e1, e2⟩ := cor_encRat_pf _ _ _ _ h; exact ⟨by rw [e1], e2⟩
  all_goals
    obtain ⟨e1, h⟩ := cor_encNat_pf _ _ _ _ h
    obtain ⟨e2, e3⟩ := cor_encNat_pf _ _ _ _ h
    exact ⟨by rw [e1, e2], e3⟩

theorem cor_encCircuit_pf : CorPF encCircuit := by
  intro a b r r' h
  obtain ⟨n, g, o⟩ := a
  obtain ⟨n', g', o'⟩ := b
  simp only [encCircuit, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := cor_encNat_pf _ _ _ _ h
  obtain ⟨e2, h2⟩ := cor_encList_pf encGate cor_encGate_pf _ _ _ _ h1
  obtain ⟨e3, h3⟩ := cor_encList_pf encNat cor_encNat_PF _ _ _ _ h2
  subst e1 e2 e3
  exact ⟨rfl, h3⟩


theorem inst_inj (N N' : ℕ) (C C' : Circuit) (d d' : ℚ)
    (h : encNat N ++ encCircuit C ++ encRat d = encNat N' ++ encCircuit C' ++ encRat d') :
    N = N' ∧ C = C' ∧ d = d' := by
  simp only [List.append_assoc] at h
  obtain ⟨e1, h1⟩ := cor_encNat_pf _ _ _ _ h
  obtain ⟨e2, h2⟩ := cor_encCircuit_pf _ _ _ _ h1
  have h3 := cor_encRat_pf d d' [] [] (by simpa using h2)
  exact ⟨e1, e2, h3.1⟩

theorem red : SearchReduces (nearPEProblem fun Γ => Γ.n = 1) fixpaProblem := by
  obtain ⟨k, hk⟩ := L56.one_player_effective
  obtain ⟨P, hP, hspec⟩ := FX.machine k
  obtain ⟨P', hP', hext⟩ := FX.extract
  refine ⟨P, P', hP, hP', fun c y hy => ?_⟩
  by_cases hc : ∃ (Γ : EFG) (δ : ℚ), (fun Γ : EFG => Γ.n = 1) Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ
  · obtain ⟨Γ, δ, hn, hδ, rfl⟩ := hc
    obtain ⟨C, N, δ', hPc, hshape, hcube, hδ'0, hδ'le, hN, hfix⟩ := hspec Γ δ hδ
    rcases hy with hy | ⟨C', N', δ'', hshape', hcube', hδ''0, hc', x, rfl, hxc, xs, hxs, hxsfix, hdist⟩
    · exact absurd ⟨C, N, δ', hshape, hcube, hδ'0, hPc⟩ hy
    · obtain ⟨rfl, rfl, rfl⟩ := inst_inj N N' C C' δ' δ'' (hPc.symm.trans hc')
      obtain ⟨ε, hε0, hεle, hfl⟩ := hfix xs hxs hxsfix
      obtain ⟨ps, hps, hpd⟩ := hk Γ hn δ hδ ε hε0 hεle _ hfl
      obtain ⟨xq, hxq, hlip⟩ := hext Γ δ N x hN
      refine Or.inr ⟨Γ, δ, hn, hδ, rfl, xq, hxq, ps, hps, ?_⟩
      have h1 := hlip xs
      have htri := (Sec2.profDist_triangle Γ (Γ.ofRat xq) (Γ.unflat (Circuit.extend xs)) ps).2.2
      have hδ' : (δ' : ℝ) ≤ (δ : ℝ) / 2 := by exact_mod_cast hδ'le
      linarith
  · exact Or.inl hc

theorem main : InFIXPa (nearPEProblem fun Γ => Γ.n = 1) :=
  ⟨T57.nearPE_total _, red⟩

end ProperEqExtensive.FX1

open ProperEqExtensive in
theorem solution : InFIXPa (nearPEProblem fun Γ => Γ.n = 1) :=
  ProperEqExtensive.FX1.main
