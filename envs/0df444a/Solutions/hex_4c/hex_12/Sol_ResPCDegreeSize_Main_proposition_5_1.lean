-- Prove2me | solution 1 for ResPCDegreeSize.Main.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:12:12.639494+00:00
-- url     : https://prove2.me/submissions/27d939b9-d7ac-4321-9cf1-b7392830c15c

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_38.hex_81.Def_ResPCDegreeSize_Main_ResolutionOverPolynomials
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_c3.hex_c8.Thm_ResPCDegreeSize_Main_fact_2_1
import Theorems.hex_87.hex_14.Thm_ResPCDegreeSize_Main_fact_2_2

open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxP51

theorem mono_D {n p : ℕ} {Q : Set (Poly n p)} {D E : ℕ} (hDE : D ≤ E) {f : Poly n p}
    (h : PCDerivable Q D f) : PCDerivable Q E f := by
  induction h with
  | ax hf hd => exact .ax hf (hd.trans hDE)
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih (hd.trans hDE)

theorem mono_Q {n p : ℕ} {Q Q' : Set (Poly n p)} {D : ℕ} (hQ : Q ⊆ Q') {f : Poly n p}
    (h : PCDerivable Q D f) : PCDerivable Q' D f := by
  induction h with
  | ax hf hd => exact .ax (hQ hf) hd
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih hd

theorem absorb {n p : ℕ} [Fact p.Prime] {Q : Set (Poly n p)} {D : ℕ} {f g : Poly n p}
    (hf : f ∈ CD Q D) (h : f.totalDegree + g.totalDegree ≤ D) : f * g ∈ CD Q D :=
  (fact_2_1 Q D).2 f g hf h

theorem absorb' {n p : ℕ} [Fact p.Prime] {Q : Set (Poly n p)} {D : ℕ} {f g : Poly n p}
    (hf : f ∈ CD Q D) (h : g.totalDegree + f.totalDegree ≤ D) : g * f ∈ CD Q D := by
  rw [mul_comm]; exact absorb hf (by omega)

theorem cube_vanish {n p : ℕ} [Fact p.Prime] {Q : Set (Poly n p)} (hQ : boolAxioms n p ⊆ Q)
    {D : ℕ} {u : Poly n p}
    (hu : ∀ a : Fin n → Bool, eval (cubePoint p a) u = 0) (hd : u.totalDegree ≤ D) :
    u ∈ CD Q D := by
  obtain ⟨-, -, huniq, -, hder⟩ := fact_2_2 u
  have h0 : (0 : Poly n p) = ML u :=
    huniq 0 (by intro m hm; simp at hm) (by intro a; simp [hu a])
  rw [← h0, sub_zero] at hder
  exact mono_Q hQ (mono_D hd hder)

theorem dmul {n p : ℕ} {a b : Poly n p} {x y : ℕ} (ha : a.totalDegree ≤ x)
    (hb : b.totalDegree ≤ y) : (a * b).totalDegree ≤ x + y :=
  (totalDegree_mul _ _).trans (add_le_add ha hb)

theorem done_sub {n p : ℕ} {g : Poly n p} {x : ℕ} (hg : g.totalDegree ≤ x) :
    (1 - g).totalDegree ≤ x :=
  (totalDegree_sub _ _).trans (max_le (by simp) hg)

theorem dsub {n p : ℕ} {a b : Poly n p} {x : ℕ} (ha : a.totalDegree ≤ x)
    (hb : b.totalDegree ≤ x) : (a - b).totalDegree ≤ x :=
  (totalDegree_sub _ _).trans (max_le ha hb)

theorem ind_eval {n p : ℕ} [Fact p.Prime] (h : Poly n p) (a : Fin n → Bool) :
    eval (cubePoint p a) (ResPCDegreeSize.Main.indicator h) =
      if eval (cubePoint p a) h = 0 then 1 else 0 := by
  unfold ResPCDegreeSize.Main.indicator
  rw [(fact_2_2 _).2.1 a]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  split_ifs with h0
  · simp [h0, zero_pow (by omega : p - 1 ≠ 0)]
  · simp [ZMod.pow_card_sub_one_eq_one h0]

theorem ind_deg {n p : ℕ} [Fact p.Prime] {r : ℕ} (h : Poly n p) (hh : h.totalDegree ≤ r) :
    (ResPCDegreeSize.Main.indicator h).totalDegree ≤ (p - 1) * r := by
  unfold ResPCDegreeSize.Main.indicator
  refine le_trans (fact_2_2 (1 - h ^ (p - 1))).2.2.2.1 ?_
  refine le_trans (totalDegree_sub _ _) (max_le (by simp) ?_)
  refine le_trans (totalDegree_pow _ _) ?_
  exact Nat.mul_le_mul_left _ hh

theorem span_deg {n p : ℕ} {S : Set (Poly n p)} {d : ℕ}
    (hS : ∀ g ∈ S, g.totalDegree ≤ d) {q : Poly n p}
    (hq : q ∈ Submodule.span (ZMod p) S) : q.totalDegree ≤ d := by
  induction hq using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => exact (totalDegree_add _ _).trans (max_le hx hy)
  | smul a x _ hx => exact (totalDegree_smul_le _ _).trans hx

theorem span_mul_mem {n p : ℕ} {S : Set (Poly n p)} {W : Submodule (ZMod p) (Poly n p)}
    {X : Poly n p} (hS : ∀ g ∈ S, X * g ∈ W) {q : Poly n p}
    (hq : q ∈ Submodule.span (ZMod p) S) : X * q ∈ W := by
  induction hq using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact W.smul_mem a hx

theorem prod_deg {n p t d : ℕ} (q : Fin t → Poly n p) (hq : ∀ j, (q j).totalDegree ≤ d)
    (s : Finset (Fin t)) :
    (∏ j ∈ s, (1 - q j ^ (p - 1))).totalDegree ≤ s.card * ((p - 1) * d) := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum; intro j _
  refine done_sub ?_
  refine (totalDegree_pow _ _).trans ?_
  exact Nat.mul_le_mul_left _ (hq j)

theorem rs_deg {n p t d : ℕ} (q : Fin t → Poly n p) (hq : ∀ j, (q j).totalDegree ≤ d) :
    (rsProduct q).totalDegree ≤ t * ((p - 1) * d) := by
  have := prod_deg (p := p) q hq Finset.univ
  simpa [rsProduct] using this

theorem oneSub_mem {n p t d D : ℕ} [Fact p.Prime] {Q : Set (Poly n p)}
    {S : Set (Poly n p)} (hSd : ∀ g ∈ S, g.totalDegree ≤ d)
    (q : Fin t → Poly n p) (hq : ∀ j, q j ∈ Submodule.span (ZMod p) S)
    (X : Poly n p) (hX : ∀ g ∈ S, X * g ∈ CD Q D) :
    ∀ s : Finset (Fin t), X.totalDegree + s.card * ((p - 1) * d) ≤ D →
      (1 - ∏ j ∈ s, (1 - q j ^ (p - 1))) * X ∈ CD Q D := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hqd : ∀ j, (q j).totalDegree ≤ d := fun j => span_deg hSd (hq j)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert j s hj ih =>
    intro hdeg
    rw [Finset.card_insert_of_notMem hj] at hdeg
    rw [Finset.prod_insert hj]
    have e : (1 - (1 - q j ^ (p - 1)) * ∏ i ∈ s, (1 - q i ^ (p - 1))) * X =
        (1 - ∏ i ∈ s, (1 - q i ^ (p - 1))) * X +
          (q j ^ (p - 2) * ∏ i ∈ s, (1 - q i ^ (p - 1))) * (X * q j) := by
      have : q j ^ (p - 1) = q j ^ (p - 2) * q j := by
        rw [← pow_succ]; congr 1; omega
      rw [this]; ring
    rw [e]
    obtain ⟨E, hE⟩ : ∃ E, E = (p - 1) * d := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = (p - 2) * d := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = s.card * E := ⟨_, rfl⟩
    have hBE : B + d = E := by
      rw [hB, hE, ← Nat.succ_mul]; congr 1; omega
    have hAE : (s.card + 1) * E = A + E := by rw [hA, Nat.succ_mul]
    rw [← hE] at hdeg
    rw [hAE] at hdeg
    refine Submodule.add_mem _ (ih (by rw [← hE, ← hA]; omega)) ?_
    apply absorb' (span_mul_mem hX (hq j))
    have h1 : (q j ^ (p - 2)).totalDegree ≤ B :=
      (totalDegree_pow _ _).trans (by rw [hB]; exact Nat.mul_le_mul_left _ (hqd j))
    have h2 := prod_deg (p := p) q hqd s
    rw [← hE, ← hA] at h2
    have h3 := dmul h1 h2
    have h4 := dmul (le_refl X.totalDegree) (hqd j)
    omega

theorem step_mem {n p t d D : ℕ} [Fact p.Prime] {Q : Set (Poly n p)}
    (L1 : Finset (Poly n p)) (hL1 : ∀ h ∈ L1, (ResPCDegreeSize.Main.indicator h).totalDegree ≤ d)
    (q1 : Fin t → Poly n p)
    (hq1 : ∀ j, q1 j ∈ Submodule.span (ZMod p)
      (ResPCDegreeSize.Main.indicator '' (L1 : Set (Poly n p))))
    (f P Y : Poly n p) (hIH : f * rsProduct q1 ∈ CD Q D)
    (hX : ∀ h ∈ L1, Y * (f * P) * ResPCDegreeSize.Main.indicator h ∈ CD Q D)
    (hdeg : Y.totalDegree + f.totalDegree + P.totalDegree + t * ((p - 1) * d) ≤ D) :
    Y * (f * P) ∈ CD Q D := by
  have hS : ∀ g ∈ ResPCDegreeSize.Main.indicator '' (L1 : Set (Poly n p)), g.totalDegree ≤ d := by
    rintro _ ⟨h, hh, rfl⟩; exact hL1 h hh
  have hqd : ∀ j, (q1 j).totalDegree ≤ d := fun j => span_deg hS (hq1 j)
  have e : Y * (f * P) = (1 - rsProduct q1) * (Y * (f * P)) + (Y * P) * (f * rsProduct q1) := by
    ring
  rw [e]
  have hXd : (Y * (f * P)).totalDegree ≤ Y.totalDegree + (f.totalDegree + P.totalDegree) :=
    dmul le_rfl (dmul le_rfl le_rfl)
  refine Submodule.add_mem _ ?_ ?_
  · have := oneSub_mem hS q1 hq1 (Y * (f * P)) (by rintro _ ⟨h, hh, rfl⟩; exact hX h hh)
      Finset.univ (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    simpa [rsProduct] using this
  · apply absorb' hIH
    have h1 := dmul (le_refl Y.totalDegree) (le_refl P.totalDegree)
    have h2 := dmul (le_refl f.totalDegree) (rs_deg (p := p) q1 hqd)
    omega

theorem claim49 {n p t d D K Δ : ℕ} [Fact p.Prime] {Q : Set (Poly n p)}
    (hQ : boolAxioms n p ⊆ Q)
    {f P : Poly n p} (hf : f.totalDegree ≤ K) (hP : P.totalDegree ≤ Δ)
    (hΔ : t * ((p - 1) * d) = Δ) (hD : K + 2 * Δ + 2 * d ≤ D)
    (L : Finset (Poly n p))
    (hw : ∀ h ∈ L, f * P * ResPCDegreeSize.Main.indicator h ∈ CD Q D)
    (L1 : Finset (Poly n p)) (q1 : Fin t → Poly n p)
    (hq1 : ∀ j, q1 j ∈ Submodule.span (ZMod p)
      (ResPCDegreeSize.Main.indicator '' (L1 : Set (Poly n p))))
    (hg1 : ∀ h ∈ L1, (ResPCDegreeSize.Main.indicator h).totalDegree ≤ d)
    (hIH : f * rsProduct q1 ∈ CD Q D)
    (h : Poly n p) (hh : (ResPCDegreeSize.Main.indicator h).totalDegree ≤ d)
    (hsub : ∀ h' ∈ L1, h' = h ∨ h' ∈ L) :
    (1 - ResPCDegreeSize.Main.indicator h) * (f * P) ∈ CD Q D := by
  have hY := done_sub hh
  have hfP := dmul hf hP
  apply step_mem L1 hg1 q1 hq1 f P _ hIH
  · intro h' hh'
    rcases hsub h' hh' with rfl | hL
    · apply cube_vanish hQ
      · intro a
        simp only [map_mul, map_sub, map_one, ind_eval]
        split_ifs <;> simp
      · have := dmul (dmul hY hfP) hh; omega
    · rw [show (1 - ResPCDegreeSize.Main.indicator h) * (f * P) *
          ResPCDegreeSize.Main.indicator h' =
          (1 - ResPCDegreeSize.Main.indicator h) * (f * P * ResPCDegreeSize.Main.indicator h')
          by ring]
      apply absorb' (hw h' hL)
      have := dmul hfP (hg1 h' hh'); omega
  · omega

theorem lit01 {n p : ℕ} [Fact p.Prime] (l : Literal n) (a : Fin n → Bool) :
    eval (cubePoint p a) (litPoly p l) = 0 ∨ eval (cubePoint p a) (litPoly p l) = 1 := by
  unfold litPoly cubePoint
  cases hp : l.pos <;> cases ha : a l.var <;> simp [ha]

theorem lit_deg {n p : ℕ} [Fact p.Prime] (l : Literal n) : (litPoly p l).totalDegree ≤ 1 := by
  unfold litPoly
  split_ifs
  · exact (totalDegree_X _).le
  · exact dsub (by simp) (totalDegree_X _).le

theorem mem_take_get {α : Type*} {l : List α} {k : ℕ} {A : α} (h : A ∈ l.take k) :
    ∃ μ, ∃ hμ : μ < l.length, μ < k ∧ l[μ] = A := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.length_take] at hi
  exact ⟨i, by omega, by omega, by simp [List.getElem_take]⟩

theorem ind_const {n p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) :
    ResPCDegreeSize.Main.indicator (C c : Poly n p) = 0 := by
  unfold ResPCDegreeSize.Main.indicator
  rw [← C_pow, ZMod.pow_card_sub_one_eq_one hc, C_1, sub_self]
  simp [ML]

theorem lc_vanish {n p : ℕ} [Fact p.Prime] (h1 h2 X : Poly n p) (α β : ZMod p)
    (a : Fin n → Bool) :
    eval (cubePoint p a) (ResPCDegreeSize.Main.indicator h1 * ResPCDegreeSize.Main.indicator h2 *
      (1 - ResPCDegreeSize.Main.indicator (C α * h1 + C β * h2)) * X) = 0 := by
  simp only [map_mul, map_sub, map_one, map_add, eval_C, ind_eval]
  by_cases e1 : eval (cubePoint p a) h1 = 0
  · by_cases e2 : eval (cubePoint p a) h2 = 0
    · simp [e1, e2]
    · simp [e2]
  · simp [e1]

theorem mul_vanish {n p : ℕ} [Fact p.Prime] (h0 g X : Poly n p) (a : Fin n → Bool) :
    eval (cubePoint p a) (ResPCDegreeSize.Main.indicator h0 *
      (1 - ResPCDegreeSize.Main.indicator (h0 * g)) * X) = 0 := by
  simp only [map_mul, map_sub, map_one, ind_eval]
  by_cases e1 : eval (cubePoint p a) h0 = 0
  · simp [e1]
  · simp [e1]

end ResPCDegreeSize.AuxP51

open ResPCDegreeSize.AuxP51 in
theorem solution {n p r t d Δ D K : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hd : d = (p - 1) * r) (hΔ : Δ = t * (p - 1) * d)
    (F : CNF n) (R : ResRefutation p F r)
    (q : Fin R.size → Fin t → Poly n p)
    (hq : ∀ ν j, q ν j ∈
      Submodule.span (ZMod p) (ResPCDegreeSize.Main.indicator '' (R.line ν : Set (Poly n p))))
    (f : Poly n p) (hf : f.totalDegree ≤ K)
    (h43 : ∀ ν, ∀ h ∈ R.line ν,
      f * rsProduct (q ν) * ResPCDegreeSize.Main.indicator h ∈ CD (encoding p F) D)
    (h46 : K + max (2 * Δ + 2 * d) (Δ + width F) ≤ D) :
    (∀ ν, f * rsProduct (q ν) ∈ CD (encoding p F) D) ∧ f ∈ CD (encoding p F) D := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd1 : 1 ≤ d := by
    rw [hd]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hΔ' : t * ((p - 1) * d) = Δ := by rw [hΔ]; ring
  have hdΔ : d ≤ Δ := by
    rw [← hΔ']
    calc d = 1 * (1 * d) := by ring
      _ ≤ t * ((p - 1) * d) := Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (by omega))
  have hD1 : K + 2 * Δ + 2 * d ≤ D := by
    have := le_max_left (2 * Δ + 2 * d) (Δ + width F); omega
  have hD2 : K + Δ + width F ≤ D := by
    have := le_max_right (2 * Δ + 2 * d) (Δ + width F); omega
  have hQ : boolAxioms n p ⊆ encoding p F := Set.subset_union_left
  have hlineEq : ∀ k (hk : k < R.size), R.line ⟨k, hk⟩ = R.lines[k] := by
    intro k hk; simp [ResRefutation.line]
  have hgd : ∀ k (hk : k < R.size), ∀ h ∈ R.lines[k],
      (ResPCDegreeSize.Main.indicator h).totalDegree ≤ d := by
    intro k hk h hh
    rw [hd]; exact ind_deg h ((R.derivation k hk).1 h hh)
  have hPd : ∀ ν, (rsProduct (q ν)).totalDegree ≤ Δ := by
    intro ν
    rw [← hΔ']
    apply rs_deg
    intro j
    apply span_deg _ (hq ν j)
    rintro _ ⟨h, hh, rfl⟩
    have := hgd ν.1 ν.2 h (by rw [← hlineEq]; exact hh)
    exact this
  have key : ∀ k (hk : k < R.size), f * rsProduct (q ⟨k, hk⟩) ∈ CD (encoding p F) D := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
    intro hk
    have prem : ∀ A ∈ R.lines.take k, ∃ q1 : Fin t → Poly n p,
        (∀ j, q1 j ∈ Submodule.span (ZMod p)
          (ResPCDegreeSize.Main.indicator '' (A : Set (Poly n p)))) ∧
        (∀ h ∈ A, (ResPCDegreeSize.Main.indicator h).totalDegree ≤ d) ∧
        f * rsProduct q1 ∈ CD (encoding p F) D := by
      intro A hA
      obtain ⟨μ, hμ, hμk, rfl⟩ := mem_take_get hA
      refine ⟨q ⟨μ, hμ⟩, ?_, hgd μ hμ, IH μ hμk hμ⟩
      intro j; have := hq ⟨μ, hμ⟩ j; rwa [hlineEq] at this
    have hP : (rsProduct (q ⟨k, hk⟩)).totalDegree ≤ Δ := hPd _
    have hw : ∀ h ∈ R.lines[k], f * rsProduct (q ⟨k, hk⟩) * ResPCDegreeSize.Main.indicator h ∈
        CD (encoding p F) D := by
      intro h hh; exact h43 ⟨k, hk⟩ h (by rw [hlineEq]; exact hh)
    have hgk := hgd k hk
    have hder := (R.derivation k hk).2
    generalize rsProduct (q ⟨k, hk⟩) = P at hP hw ⊢
    generalize R.lines[k] = L at hder hw hgk
    have hfP := dmul hf hP
    cases hder with
    | initial hL =>
      cases hL with
      | zero =>
        have hw0 := hw 0 (Finset.mem_singleton_self _)
        rw [show f * P = f * P * ResPCDegreeSize.Main.indicator 0 +
          (f * P - f * P * ResPCDegreeSize.Main.indicator 0) by ring]
        refine Submodule.add_mem _ hw0 (cube_vanish hQ ?_ ?_)
        · intro a; simp [ind_eval]
        · exact dsub (by omega) (by have := dmul hfP (hgk 0 (Finset.mem_singleton_self _)); omega)
      | bool i =>
        have m1 : (X i : Poly n p) ∈ ({X i, X i - 1} : Finset (Poly n p)) :=
          Finset.mem_insert_self _ _
        have m2 : (X i - 1 : Poly n p) ∈ ({X i, X i - 1} : Finset (Poly n p)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [show f * P = f * P * ResPCDegreeSize.Main.indicator (X i) +
          f * P * ResPCDegreeSize.Main.indicator (X i - 1) +
          (f * P - f * P * ResPCDegreeSize.Main.indicator (X i) -
            f * P * ResPCDegreeSize.Main.indicator (X i - 1)) by ring]
        refine Submodule.add_mem _ (Submodule.add_mem _ (hw _ m1) (hw _ m2)) (cube_vanish hQ ?_ ?_)
        · intro a
          simp only [map_mul, map_sub, map_one, ind_eval, eval_X, cubePoint]
          cases a i <;> simp
        · have e1 := dmul hfP (hgk _ m1)
          have e2 := dmul hfP (hgk _ m2)
          exact dsub (dsub (by omega) (by omega)) (by omega)
      | clause J hJ =>
        have hJw : J.card ≤ width F := by
          unfold width; exact Finset.le_sup (f := Finset.card) hJ
        have hmem : ∀ l ∈ J, (1 - litPoly p l) ∈ clauseLine p J := by
          intro l hl; unfold clauseLine; exact Finset.mem_image_of_mem _ hl
        have hlitW : ∀ l ∈ J, litPoly p l * (f * P) ∈ CD (encoding p F) D := by
          intro l hl
          have hwl := hw _ (hmem l hl)
          rw [show litPoly p l * (f * P) =
            f * P * ResPCDegreeSize.Main.indicator (1 - litPoly p l) +
            (litPoly p l * (f * P) - f * P * ResPCDegreeSize.Main.indicator (1 - litPoly p l))
            by ring]
          refine Submodule.add_mem _ hwl (cube_vanish hQ ?_ ?_)
          · intro a
            simp only [map_mul, map_sub, map_one, ind_eval]
            rcases lit01 (p := p) l a with h | h <;> simp [h]
          · have e1 := dmul (lit_deg (p := p) l) hfP
            have e2 := dmul hfP (hgk _ (hmem l hl))
            exact dsub (by omega) (by omega)
        have tele : ∀ s ⊆ J, (1 - ∏ l ∈ s, (1 - litPoly p l)) * (f * P) ∈
            CD (encoding p F) D := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert l s hl ih =>
            intro hs
            rw [Finset.prod_insert hl]
            rw [show (1 - (1 - litPoly p l) * ∏ x ∈ s, (1 - litPoly p x)) * (f * P) =
              (1 - ∏ x ∈ s, (1 - litPoly p x)) * (f * P) +
              (∏ x ∈ s, (1 - litPoly p x)) * (litPoly p l * (f * P)) by ring]
            refine Submodule.add_mem _ (ih ((Finset.subset_insert _ _).trans hs)) ?_
            apply absorb' (hlitW l (hs (Finset.mem_insert_self _ _)))
            have hc := Finset.card_le_card hs
            rw [Finset.card_insert_of_notMem hl] at hc
            have h1 : (∏ x ∈ s, (1 - litPoly p x)).totalDegree ≤ s.card := by
              refine (totalDegree_finsetProd _ _).trans ?_
              calc ∑ x ∈ s, (1 - litPoly p x).totalDegree ≤ ∑ x ∈ s, 1 :=
                    Finset.sum_le_sum (fun x _ => done_sub (lit_deg x))
                _ = s.card := by simp
            have h2 := dmul (lit_deg (p := p) l) hfP
            omega
        have hQJ : falsityPoly p J ∈ CD (encoding p F) D := by
          have hdeg : (falsityPoly p J).totalDegree ≤ J.card := by
            unfold falsityPoly
            refine (totalDegree_finsetProd _ _).trans ?_
            calc ∑ x ∈ J, (1 - litPoly p x).totalDegree ≤ ∑ x ∈ J, 1 :=
                  Finset.sum_le_sum (fun x _ => done_sub (lit_deg x))
              _ = J.card := by simp
          exact PCDerivable.ax (Set.mem_union_right _ ⟨J, hJ, rfl⟩) (by omega)
        rw [show f * P = falsityPoly p J * (f * P) + (1 - falsityPoly p J) * (f * P) by ring]
        refine Submodule.add_mem _ (absorb hQJ ?_) ?_
        · have : (falsityPoly p J).totalDegree ≤ J.card := by
            unfold falsityPoly
            refine (totalDegree_finsetProd _ _).trans ?_
            calc ∑ x ∈ J, (1 - litPoly p x).totalDegree ≤ ∑ x ∈ J, 1 :=
                  Finset.sum_le_sum (fun x _ => done_sub (lit_deg x))
              _ = J.card := by simp
          omega
        · unfold falsityPoly; exact tele J le_rfl
    | weaken hA hAB =>
      obtain ⟨q1, hq1, hg1, hIH⟩ := prem _ hA
      have := step_mem _ hg1 q1 hq1 f P 1 hIH
        (fun h hh => by rw [one_mul]; exact hw h (hAB hh))
        (by rw [hΔ']; simp only [totalDegree_one]; omega)
      simpa using this
    | deleteConst c hc hA =>
      obtain ⟨q1, hq1, hg1, hIH⟩ := prem _ hA
      have := step_mem _ hg1 q1 hq1 f P 1 hIH
        (fun h hh => by
          rw [one_mul]
          rcases Finset.mem_insert.mp hh with rfl | hh
          · rw [ind_const c hc, mul_zero]; exact Submodule.zero_mem _
          · exact hw h hh)
        (by rw [hΔ']; simp only [totalDegree_one]; omega)
      simpa using this
    | @linComb A B h1 h2 α β hA hB =>
      obtain ⟨q1, hq1, hg1, hIH1⟩ := prem _ hA
      obtain ⟨q2, hq2, hg2, hIH2⟩ := prem _ hB
      have m3 := Finset.mem_insert_self (C α * h1 + C β * h2) (A ∪ B)
      have d1 := hg1 h1 (Finset.mem_insert_self _ _)
      have d2 := hg2 h2 (Finset.mem_insert_self _ _)
      have d3 := hgk _ m3
      have c1 := claim49 hQ hf hP hΔ' hD1 _ hw _ q1 hq1 hg1 hIH1 h1 d1 (by
        intro h' hh'
        rcases Finset.mem_insert.mp hh' with rfl | hh'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hh')))
      have c2 := claim49 hQ hf hP hΔ' hD1 _ hw _ q2 hq2 hg2 hIH2 h2 d2 (by
        intro h' hh'
        rcases Finset.mem_insert.mp hh' with rfl | hh'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hh')))
      rw [show f * P = (1 - ResPCDegreeSize.Main.indicator h1) * (f * P) +
        ResPCDegreeSize.Main.indicator h1 * ((1 - ResPCDegreeSize.Main.indicator h2) * (f * P)) +
        (ResPCDegreeSize.Main.indicator h1 * ResPCDegreeSize.Main.indicator h2 *
          (1 - ResPCDegreeSize.Main.indicator (C α * h1 + C β * h2))) * (f * P) +
        (ResPCDegreeSize.Main.indicator h1 * ResPCDegreeSize.Main.indicator h2) *
          (f * P * ResPCDegreeSize.Main.indicator (C α * h1 + C β * h2)) by ring]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ c1 ?_) ?_) ?_
      · apply absorb' c2
        have := dmul (done_sub d2) hfP; omega
      · apply cube_vanish hQ (fun a => lc_vanish h1 h2 (f * P) α β a)
        have := dmul (dmul (dmul d1 d2) (done_sub d3)) hfP; omega
      · apply absorb' (hw _ m3)
        have := dmul d1 d2; have := dmul hfP d3; omega
    | @mul A h0 g hA =>
      obtain ⟨q1, hq1, hg1, hIH⟩ := prem _ hA
      have m3 := Finset.mem_insert_self (h0 * g) A
      have d1 := hg1 h0 (Finset.mem_insert_self _ _)
      have d3 := hgk _ m3
      have c1 := claim49 hQ hf hP hΔ' hD1 _ hw _ q1 hq1 hg1 hIH h0 d1 (by
        intro h' hh'
        rcases Finset.mem_insert.mp hh' with rfl | hh'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_insert_of_mem hh'))
      rw [show f * P = (1 - ResPCDegreeSize.Main.indicator h0) * (f * P) +
        (ResPCDegreeSize.Main.indicator h0 * (1 - ResPCDegreeSize.Main.indicator (h0 * g))) *
          (f * P) +
        ResPCDegreeSize.Main.indicator h0 * (f * P * ResPCDegreeSize.Main.indicator (h0 * g))
        by ring]
      refine Submodule.add_mem _ (Submodule.add_mem _ c1 ?_) ?_
      · apply cube_vanish hQ (fun a => mul_vanish h0 g (f * P) a)
        have := dmul (dmul d1 (done_sub d3)) hfP; omega
      · apply absorb' (hw _ m3)
        have := dmul hfP d3; omega
  refine ⟨fun ν => key ν.1 ν.2, ?_⟩
  -- the last line is empty
  have hne : R.lines ≠ [] := by
    intro h; have := R.ends_empty; rw [h] at this; simp at this
  have hlen : 0 < R.lines.length := List.length_pos_iff.mpr hne
  have hlast : R.lines[R.lines.length - 1] = ∅ := by
    have := R.ends_empty
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : R.lines.length - 1 < R.lines.length)] at this
    simpa using this
  have hk := key (R.lines.length - 1) (by simp only [ResRefutation.size]; omega)
  have hq0 : ∀ j, q ⟨R.lines.length - 1, by simp only [ResRefutation.size]; omega⟩ j = 0 := by
    intro j
    have := hq ⟨R.lines.length - 1, by simp only [ResRefutation.size]; omega⟩ j
    rw [hlineEq, hlast] at this
    simpa using this
  have h1 : rsProduct (q ⟨R.lines.length - 1, by simp only [ResRefutation.size]; omega⟩) = 1 := by
    unfold rsProduct
    simp only [hq0]
    rw [zero_pow (by omega : p - 1 ≠ 0)]
    simp
  rw [h1, mul_one] at hk
  exact hk
