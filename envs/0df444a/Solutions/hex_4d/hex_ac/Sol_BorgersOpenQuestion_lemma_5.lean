-- Prove2me | solution 1 for BorgersOpenQuestion.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:42:02.231885+00:00
-- url     : https://prove2.me/submissions/596ce67c-b630-4950-ae3b-992032c93829

import Definitions.hex_03.hex_2e.Def_BorgersOpenQuestion_Lemma5Env
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

open BorgersOpenQuestion BorgersOpenQuestion.Outcome3
private abbrev P := Outcome3
private abbrev U := Fin 2 → P → ℝ

private def pr (i : Fin 2) (x y : P) : Fin 2 → P := if i = 0 then ![x,y] else ![y,x]
private noncomputable def val (u : U) (i : Fin 2) (x y : P) := expectedUtility (u i) (ghat (pr i x y))
private lemma other (i : Fin 2) : (1-i : Fin 2) ≠ i := by fin_cases i <;> decide
private lemma upd (s : Fin 2 → P) (i : Fin 2) (x : P) :
    Function.update s i x = pr i x (s (1-i)) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [pr,Function.update_of_ne,Fin.reduceFinMk]

private lemma sumP (v : P → ℝ) : ∑ z, v z = v a + v b + v c := by
  have U : (Finset.univ : Finset P) = {a,b,c} := rfl
  rw [U, Finset.sum_insert (by decide), Finset.sum_insert (by decide),Finset.sum_singleton,add_assoc]

private lemma evalVal (u : U) (i : Fin 2) (x y : P) : val u i x y =
    let p := cellHat (pr i x y 0) (pr i x y 1)
    p.1 * u i a + p.2.1 * u i b + p.2.2 * u i c := by
  change (∑ z, cellVec (cellHat _ _) z * u i z) = _
  rw [sumP]
  rfl

private def Step (u : U) (i : Fin 2) (l k n : List P) :=
  ∀ x ∈ l, x ∉ n → ∃ d, ∀ y ∈ k, val u i x y < val u i d y

private lemma stepBound {u : U} {i : Fin 2} {l k n : List P} {m : ℕ}
    (hl : ∀ x ∈ udk ghat u m i, x ∈ l)
    (hk : ∀ y ∈ udk ghat u m (1-i), y ∈ k) (cut : Step u i l k n) :
    ∀ x ∈ udk ghat u (m+1) i, x ∈ n := by
  intro x hx
  by_contra h
  obtain ⟨d,hd⟩ := cut x (hl _ hx.1) h
  apply hx.2
  refine ⟨d,fun s hs => ?_⟩
  rw [upd,upd]
  exact hd _ (hk _ (hs _ (other i)))

private lemma initB {u : U} {i : Fin 2} : ∀ x ∈ udk ghat u 0 i, x ∈ [a,b,c] := by
  intro x _; cases x <;> simp

private def Cert (u : U) (t : P) := (∀ i x, val u i x t ≤ val u i t t) ∧
  ∀ (i : Fin 2) x, x ∈ udk ghat u 2 i → x = t

private lemma caseabc (u : U) (h00 : u 0 b < u 0 a) (h01 : u 0 c < u 0 b) (h10 : u 1 b < u 1 a) (h11 : u 1 c < u 1 b) : Cert u a := by
  constructor
  · intro i x
    fin_cases i <;> cases x <;> norm_num [evalVal, pr, cellHat] <;> linarith
  ·
    have b00 : ∀ x ∈ udk ghat u 1 0, x ∈ [a] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨a, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b01 : ∀ x ∈ udk ghat u 1 1, x ∈ [a,b] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · refine ⟨a, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b10 : ∀ x ∈ udk ghat u 2 0, x ∈ [a] := by
      apply stepBound (l := [a]) (k := [a,b]) b00 b01
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · simp_all
    have b11 : ∀ x ∈ udk ghat u 2 1, x ∈ [a] := by
      apply stepBound (l := [a,b]) (k := [a]) b01 b00
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    intro i x hx
    fin_cases i
    · simpa using b10 x hx
    · simpa using b11 x hx
private lemma caseacb (u : U) (h00 : u 0 c < u 0 a) (h01 : u 0 b < u 0 c) (h10 : u 1 c < u 1 a) (h11 : u 1 b < u 1 c) : Cert u a := by
  constructor
  · intro i x
    fin_cases i <;> cases x <;> norm_num [evalVal, pr, cellHat] <;> linarith
  ·
    have b00 : ∀ x ∈ udk ghat u 1 0, x ∈ [a,c] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨a, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    have b01 : ∀ x ∈ udk ghat u 1 1, x ∈ [a] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · refine ⟨a, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b10 : ∀ x ∈ udk ghat u 2 0, x ∈ [a] := by
      apply stepBound (l := [a,c]) (k := [a]) b00 b01
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b11 : ∀ x ∈ udk ghat u 2 1, x ∈ [a] := by
      apply stepBound (l := [a]) (k := [a,c]) b01 b00
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · simp_all
    intro i x hx
    fin_cases i
    · simpa using b10 x hx
    · simpa using b11 x hx
private lemma casebac (u : U) (h00 : u 0 a < u 0 b) (h01 : u 0 c < u 0 a) (h10 : u 1 a < u 1 b) (h11 : u 1 c < u 1 a) : Cert u b := by
  constructor
  · intro i x
    fin_cases i <;> cases x <;> norm_num [evalVal, pr, cellHat] <;> linarith
  ·
    have b00 : ∀ x ∈ udk ghat u 1 0, x ∈ [a,b] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b01 : ∀ x ∈ udk ghat u 1 1, x ∈ [b] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b10 : ∀ x ∈ udk ghat u 2 0, x ∈ [b] := by
      apply stepBound (l := [a,b]) (k := [b]) b00 b01
      intro x hx hn
      cases x
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
      · simp_all
    have b11 : ∀ x ∈ udk ghat u 2 1, x ∈ [b] := by
      apply stepBound (l := [b]) (k := [a,b]) b01 b00
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · simp_all
    intro i x hx
    fin_cases i
    · simpa using b10 x hx
    · simpa using b11 x hx
private lemma casebca (u : U) (h00 : u 0 c < u 0 b) (h01 : u 0 a < u 0 c) (h10 : u 1 c < u 1 b) (h11 : u 1 a < u 1 c) : Cert u b := by
  constructor
  · intro i x
    fin_cases i <;> cases x <;> norm_num [evalVal, pr, cellHat] <;> linarith
  ·
    have b00 : ∀ x ∈ udk ghat u 1 0, x ∈ [b,c] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
      · simp_all
    have b01 : ∀ x ∈ udk ghat u 1 1, x ∈ [b] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b10 : ∀ x ∈ udk ghat u 2 0, x ∈ [b] := by
      apply stepBound (l := [b,c]) (k := [b]) b00 b01
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b11 : ∀ x ∈ udk ghat u 2 1, x ∈ [b] := by
      apply stepBound (l := [b]) (k := [b,c]) b01 b00
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · simp_all
    intro i x hx
    fin_cases i
    · simpa using b10 x hx
    · simpa using b11 x hx
private lemma casecab (u : U) (h00 : u 0 a < u 0 c) (h01 : u 0 b < u 0 a) (h10 : u 1 a < u 1 c) (h11 : u 1 b < u 1 a) : Cert u c := by
  constructor
  · intro i x
    fin_cases i <;> cases x <;> norm_num [evalVal, pr, cellHat] <;> linarith
  ·
    have b00 : ∀ x ∈ udk ghat u 1 0, x ∈ [c] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    have b01 : ∀ x ∈ udk ghat u 1 1, x ∈ [a,c] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    have b10 : ∀ x ∈ udk ghat u 2 0, x ∈ [c] := by
      apply stepBound (l := [c]) (k := [a,c]) b00 b01
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · simp_all
    have b11 : ∀ x ∈ udk ghat u 2 1, x ∈ [c] := by
      apply stepBound (l := [a,c]) (k := [c]) b01 b00
      intro x hx hn
      cases x
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
      · simp_all
    intro i x hx
    fin_cases i
    · simpa using b10 x hx
    · simpa using b11 x hx
private lemma casecba (u : U) (h00 : u 0 b < u 0 c) (h01 : u 0 a < u 0 b) (h10 : u 1 b < u 1 c) (h11 : u 1 a < u 1 b) : Cert u c := by
  constructor
  · intro i x
    fin_cases i <;> cases x <;> norm_num [evalVal, pr, cellHat] <;> linarith
  ·
    have b00 : ∀ x ∈ udk ghat u 1 0, x ∈ [c] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    have b01 : ∀ x ∈ udk ghat u 1 1, x ∈ [b,c] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
      · simp_all
    have b10 : ∀ x ∈ udk ghat u 2 0, x ∈ [c] := by
      apply stepBound (l := [c]) (k := [b,c]) b00 b01
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · simp_all
    have b11 : ∀ x ∈ udk ghat u 2 1, x ∈ [c] := by
      apply stepBound (l := [b,c]) (k := [c]) b01 b00
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    intro i x hx
    fin_cases i
    · simpa using b10 x hx
    · simpa using b11 x hx
private lemma casespecial (u : U) (h00 : u 0 a < u 0 b) (h01 : u 0 c < u 0 a) (h10 : u 1 a < u 1 c) (h11 : u 1 b < u 1 a) : Cert u a := by
  constructor
  · intro i x
    fin_cases i <;> cases x <;> norm_num [evalVal, pr, cellHat] <;> linarith
  ·
    have b00 : ∀ x ∈ udk ghat u 1 0, x ∈ [a,b] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · refine ⟨b, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    have b01 : ∀ x ∈ udk ghat u 1 1, x ∈ [a,c] := by
      apply stepBound (l := [a,b,c]) (k := [a,b,c]) initB initB
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨c, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    have b10 : ∀ x ∈ udk ghat u 2 0, x ∈ [a] := by
      apply stepBound (l := [a,b]) (k := [a,c]) b00 b01
      intro x hx hn
      cases x
      · simp_all
      · refine ⟨a, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
      · simp_all
    have b11 : ∀ x ∈ udk ghat u 2 1, x ∈ [a] := by
      apply stepBound (l := [a,c]) (k := [a,b]) b01 b00
      intro x hx hn
      cases x
      · simp_all
      · simp_all
      · refine ⟨a, ?_⟩
        intro y hy
        cases y <;> norm_num [evalVal, pr, cellHat] at hy ⊢ <;> first | contradiction | linarith
    intro i x hx
    fin_cases i
    · simpa using b10 x hx
    · simpa using b11 x hx
theorem solution (f : (Fin 2 → Outcome3 → Outcome3 → Prop) → Outcome3)
    (hfhat : f thetaHat = Outcome3.a)
    (hfuna : ∀ θ ∈ unaDomain (Fin 2) Outcome3 ∩ strictDomain (Fin 2) Outcome3,
      ∀ (i : Fin 2) (z : Outcome3), θ i (f θ) z) :
    (∀ (i : Fin 2), ∀ θ ∈ ThetaHat, ∀ u ∈ omegaAt OmegaHat θ, ∀ k : ℕ, 2 ≤ k →
        udk ghat u k i = {f θ}) ∧
      UDInfImplements ThetaHat OmegaHat f ghat := by
  classical
  have cert (θ) (hθ : θ ∈ ThetaHat) (u) (hu : u ∈ omegaAt OmegaHat θ) : Cert u (f θ) := by
    rcases hθ with h | h
    · have top (i : Fin 2) (x : P) (hx : x ≠ f θ) : u i x < u i (f θ) := by
        exact lt_of_not_ge fun H => hx (h.2.2 _ _ i ((hu.2 _ _ _).mpr H) (hfuna θ h i x))
      have transfer (x y : P) (H : u 0 x < u 0 y) : u 1 x < u 1 y := by
        exact lt_of_not_ge fun H' => H.not_ge ((hu.2 _ _ _).mp ((h.1.2 x y 0 1).mpr ((hu.2 _ _ _).mpr H')))
      have diff (x y : P) (hn : x ≠ y) : u 0 x ≠ u 0 y := fun H =>
        hn (h.2.2 _ _ 0 ((hu.2 _ _ _).mpr H.ge) ((hu.2 _ _ _).mpr H.le))
      cases he : f θ
      · rw [he] at top
        rcases (diff b c (by decide)).lt_or_gt with hxy | hyx
        · exact caseacb u (top 0 c (by decide)) hxy (top 1 c (by decide)) (transfer _ _ hxy)
        · exact caseabc u (top 0 b (by decide)) hyx (top 1 b (by decide)) (transfer _ _ hyx)
      · rw [he] at top
        rcases (diff a c (by decide)).lt_or_gt with hxy | hyx
        · exact casebca u (top 0 c (by decide)) hxy (top 1 c (by decide)) (transfer _ _ hxy)
        · exact casebac u (top 0 a (by decide)) hyx (top 1 a (by decide)) (transfer _ _ hyx)
      · rw [he] at top
        rcases (diff a b (by decide)).lt_or_gt with hxy | hyx
        · exact casecba u (top 0 b (by decide)) hxy (top 1 b (by decide)) (transfer _ _ hxy)
        · exact casecab u (top 0 a (by decide)) hyx (top 1 a (by decide)) (transfer _ _ hyx)
    · have eq : θ = thetaHat := h
      subst θ
      rw [hfhat]
      apply casespecial <;> apply lt_of_not_ge <;> intro H <;> apply (hu.2 _ _ _).mpr at H <;> revert H <;> unfold thetaHat <;> decide
  have eqs (i : Fin 2) (θ) (hθ : θ ∈ ThetaHat) (u) (hu : u ∈ omegaAt OmegaHat θ) (k : ℕ)
      (hk : 2 ≤ k) : udk ghat u k i = {f θ} := by
    obtain ⟨ne,upper⟩ := cert θ hθ u hu
    let q : Fin 2 → P := fun _ => f θ
    have keep (n : ℕ) : ∀ j, f θ ∈ udk ghat u n j := by
      induction n with
      | zero => exact fun _ => trivial
      | succ n ih =>
        intro j
        refine ⟨ih j, ?_⟩
        rintro ⟨x,hx⟩
        have H := hx q (fun l _ => ih l)
        rw [upd,upd] at H
        exact H.not_ge (ne j x)
    have dec : Antitone (fun n => udk ghat u n i) := antitone_nat_of_succ_le fun _ _ h => h.1
    exact Set.Subset.antisymm (fun x hx => upper i x (dec hk hx)) (Set.singleton_subset_iff.mpr (keep k i))
  refine ⟨eqs, ?_⟩
  intro θ hθ u hu
  let q : Fin 2 → P := fun _ => f θ
  have out : ghat q = dirac (f θ) := by
    ext x
    change cellVec (cellHat (f θ) (f θ)) x = (Pi.single (M := fun _ : P => ℝ) (f θ) 1) x
    cases f θ <;> cases x <;> simp [cellHat, cellVec, Pi.single_apply]
  apply Set.Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    have e : s = q := by
      funext i
      have H := Set.mem_iInter.mp (hs i trivial) 1
      rwa [eqs i θ hθ u hu 2 (by decide)] at H
    exact e ▸ out
  · refine Set.singleton_subset_iff.mpr ⟨q, ?_,out⟩
    intro i _
    apply Set.mem_iInter.mpr
    intro k
    have H : f θ ∈ udk ghat u (k+2) i := by rw [eqs i θ hθ u hu _ (by omega)]; rfl
    exact H.1
