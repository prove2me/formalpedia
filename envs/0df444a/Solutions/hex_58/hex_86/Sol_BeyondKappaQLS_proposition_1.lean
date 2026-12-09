-- Prove2me | solution 1 for BeyondKappaQLS.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T06:32:37.033099+00:00
-- url     : https://prove2.me/submissions/a2cd66a4-f9b8-4ab6-b981-030e6e79ec46

import Definitions.hex_a2.hex_7c.Def_BeyondKappaQLS_GenInverse

set_option autoImplicit false

open Set BeyondKappaQLS

private theorem real_cut_lub {h : ℝ → ℝ} {q y : ℝ}
    (hleft : ∀ ⦃x⦄, x < q → h x ≤ y) (hright : ∀ ⦃x⦄, q < x → y < h x) :
    IsLUB {x : ℝ | h x ≤ y} q := by
  constructor
  · intro x hx
    exact le_of_not_gt (fun h => (not_lt_of_ge hx) (hright h))
  · intro x hx
    apply le_of_not_gt
    intro hxq
    obtain ⟨t, hxt, htq⟩ := exists_between hxq
    exact (not_lt_of_ge (hx (hleft htq))) hxt

private theorem real_cut_glb {h : ℝ → ℝ} {q y : ℝ}
    (hleft : ∀ ⦃x⦄, x < q → h x ≤ y) (hright : ∀ ⦃x⦄, q < x → y < h x) :
    IsGLB {x : ℝ | y < h x} q := by
  constructor
  · intro x hx
    exact le_of_not_gt (fun h => (not_lt_of_ge (hleft h)) hx)
  · intro x hx
    apply le_of_not_gt
    intro hqx
    obtain ⟨t, hqt, htx⟩ := exists_between hqx
    exact (not_lt_of_ge (hx (hright hqt))) htx

theorem solution (f g : ℝ → ℝ) (hf : Monotone f) (y : ℝ)
    (hlow : ∃ x, f x < y) (hup : ∃ x, y < f x)
    (hg : ∀ x, Function.leftLim f x ≤ g x ∧ g x ≤ Function.rightLim f x) :
    ∃ q : ℝ, genInv f y = (q : EReal) ∧
      IsLUB {x : ℝ | f x ≤ y} q ∧ IsLUB {x : ℝ | g x ≤ y} q ∧
      IsGLB {x : ℝ | y < f x} q ∧ IsGLB {x : ℝ | y < g x} q ∧
      IsGreatest {x : ℝ | IsQuantile f y x} q ∧
      Function.leftLim f q ≤ y ∧ y ≤ Function.rightLim f q := by
  let S : Set ℝ := {x | f x ≤ y}
  let q := sSup S
  have hs : S.Nonempty := by
    obtain ⟨x, hx⟩ := hlow
    exact ⟨x, hx.le⟩
  have hb : BddAbove S := by
    obtain ⟨x, hx⟩ := hup
    refine ⟨x, ?_⟩
    intro t ht
    exact le_of_not_gt (fun h => (not_lt_of_ge ht) (hx.trans_le (hf h.le)))
  have hfl : ∀ ⦃t : ℝ⦄, t < q → f t ≤ y := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup hs ht
    exact (hf htu.le).trans hu
  have hfr : ∀ ⦃t : ℝ⦄, q < t → y < f t := by
    intro t ht
    exact lt_of_not_ge (fun h => (not_le_of_gt ht) (le_csSup hb h))
  have hgl : ∀ ⦃t : ℝ⦄, t < q → g t ≤ y := by
    intro t ht
    obtain ⟨u, htu, huq⟩ := exists_between ht
    exact (hg t).2.trans ((hf.rightLim_le htu).trans (hfl huq))
  have hgr : ∀ ⦃t : ℝ⦄, q < t → y < g t := by
    intro t ht
    obtain ⟨u, hqu, hut⟩ := exists_between ht
    exact (hfr hqu).trans_le ((hf.le_leftLim hut).trans (hg t).1)
  have hql : Function.leftLim f q ≤ y := by
    rw [hf.leftLim_eq_sSup]
    obtain ⟨u, hu⟩ := exists_lt q
    refine csSup_le ⟨f u, u, hu, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hfl ht
  have hqr : y ≤ Function.rightLim f q := by
    rw [hf.rightLim_eq_sInf]
    obtain ⟨u, hu⟩ := exists_gt q
    refine le_csInf ⟨f u, u, hu, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hfr ht).le
  have hquant : IsGreatest {x : ℝ | IsQuantile f y x} q := by
    refine ⟨⟨hql, hqr⟩, ?_⟩
    intro t ht
    apply le_of_not_gt
    intro hqt
    obtain ⟨u, hqu, hut⟩ := exists_between hqt
    exact (not_lt_of_ge ht.1) ((hfr hqu).trans_le (hf.le_leftLim hut))
  have hE : IsGreatest ((fun x : ℝ => (x : EReal)) '' {x : ℝ | IsQuantile f y x}) (q : EReal) := by
    refine ⟨⟨q, hquant.1, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change (t : EReal) ≤ (q : EReal)
    exact_mod_cast hquant.2 ht
  exact ⟨q, hE.csSup_eq, real_cut_lub hfl hfr, real_cut_lub hgl hgr,
    real_cut_glb hfl hfr, real_cut_glb hgl hgr, hquant, hql, hqr⟩

#print axioms solution
