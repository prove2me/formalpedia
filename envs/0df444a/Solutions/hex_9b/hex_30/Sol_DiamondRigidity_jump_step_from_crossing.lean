-- Prove2me | solution 1 for DiamondRigidity.jump_step_from_crossing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:44:43.319213+00:00
-- url     : https://prove2.me/submissions/4d07872f-6b08-426f-8d59-5635598a2bc5

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_54.hex_b8.Thm_DiamondRigidity_Poset_lt_trans
import Theorems.hex_79.hex_ba.Thm_DiamondRigidity_gridLe_setCoord
import Theorems.hex_23.hex_e1.Thm_DiamondRigidity_gridLt_implies_sum_lt
import Theorems.hex_ca.hex_02.Thm_DiamondRigidity_gridLt_setCoord
import Theorems.hex_8d.hex_0e.Thm_DiamondRigidity_inGrid_rank_le
import Theorems.hex_09.hex_dc.Thm_DiamondRigidity_not_incomp_below_of_bot_mem
import Theorems.hex_d7.hex_bb.Thm_DiamondRigidity_rooted_missing_below_must_be_middle
import Theorems.hex_a6.hex_b9.Thm_DiamondRigidity_setCoord_self

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} {dims : Fin n → Nat}
    {F : GridPt n → Prop} (hFdec : ∀ x, Decidable (F x))
    (hsat : DiamondSaturated (gridPoset n) (InGrid dims) F)
    (h0F : F (gridZero n))
    (i : Fin n) (r : Nat) (hr2 : r < dims i) :
    ∀ k : Nat, ∀ b d : GridPt n,
      F b → F d → (gridPoset n).lt b d → b i < r → r ≤ d i →
      sumFin n (fun j => dims j - 1) ≤ sumFin n b + k →
      ∃ u : GridPt n, F u ∧ F (setCoord u i r) ∧ u i < r := by
  let R := sumFin n (fun j => dims j - 1)
  have h0min : ∀ x, InGrid dims x → gridLe (gridZero n) x := fun _ _ _ => Nat.zero_le _
  intro k
  induction k with
  | zero =>
    intro b d hbF hdF hbd _ _ hk
    have hsb_lt : sumFin n b < sumFin n d := gridLt_implies_sum_lt hbd
    have hsd_le : sumFin n d ≤ R := inGrid_rank_le (hsat.1 d hdF)
    have h1 : sumFin n d ≤ sumFin n b := Nat.le_trans hsd_le (by simpa [R] using hk)
    exact False.elim (Nat.not_lt_of_ge h1 hsb_lt)
  | succ k ih =>
    intro b d hbF hdF hbd hbi hdi hk
    let T := setCoord b i r
    have hT_in : InGrid dims T := by
      intro j
      simp only [T, setCoord]
      split
      · next h =>
        have hj : j = i := Fin.ext h
        subst hj; exact hr2
      · exact hsat.1 b hbF j
    have hT_le_d : gridLe T d := by
      intro j
      simp only [T, setCoord]
      split
      · next h =>
        have hj : j = i := Fin.ext h
        subst hj; exact hdi
      · exact hbd.1 j
    cases hFdec T with
    | isTrue hTF =>
      exact ⟨b, hbF, hTF, hbi⟩
    | isFalse hT_notF =>
      have hTd_lt : (gridPoset n).lt T d := by
        refine ⟨hT_le_d, ?_⟩
        intro heq; rw [heq] at hT_notF; exact hT_notF hdF
      rcases hsat.2.2 T hT_in hT_notF with ⟨a, x, y, z, ha, hx, hy, hz, hdiam⟩
      have hmid := rooted_missing_below_must_be_middle (gridPoset n)
        hsat.1 h0min h0F hdF hTd_lt hsat.2.1 ha hx hy hz hdiam
      have hpair : ∃ b' d' : GridPt n, F b' ∧ F d' ∧
          (gridPoset n).lt T d' ∧ (gridPoset n).lt b' d' ∧ (gridPoset n).Incomp T b' := by
        rcases hmid with ⟨hxeq, hyF, hzF⟩ | ⟨hyeq, hxF, hzF⟩
        · rw [hxeq] at hdiam
          exact ⟨y, z, hyF, hzF, hdiam.2.2.1, hdiam.2.2.2.1, hdiam.2.2.2.2⟩
        · rw [hyeq] at hdiam
          exact ⟨x, z, hxF, hzF, hdiam.2.2.2.1, hdiam.2.2.1,
            ⟨hdiam.2.2.2.2.2, hdiam.2.2.2.2.1⟩⟩
      rcases hpair with ⟨b', d', hb'F, hd'F, hTd', hb'd', hinc⟩
      have hbd' : (gridPoset n).lt b d' := (gridPoset n).lt_trans (gridLt_setCoord b i hbi) hTd'
      have hnotinc_bb' := not_incomp_below_of_bot_mem (gridPoset n) hsat.1 h0min h0F hsat.2.1
        hbF hb'F hd'F hbd' hb'd'
      have hb_lt_b' : (gridPoset n).lt b b' := by
        cases decGridLe b b' with
        | isTrue hle =>
          refine ⟨hle, ?_⟩
          intro heq; subst heq
          exact hinc.2 (gridLe_setCoord b i (Nat.le_of_lt hbi))
        | isFalse hnot1 =>
          cases decGridLe b' b with
          | isTrue hle' =>
            exact False.elim (hinc.2 (gridLe_trans b' b T hle' (gridLe_setCoord b i (Nat.le_of_lt hbi))))
          | isFalse hnot2 =>
            exact False.elim (hnotinc_bb' ⟨hnot1, hnot2⟩)
      -- Because b ≤ b' and T ≰ b', necessarily b' i < r!
      have hb'i_lt : b' i < r := by
        cases Nat.decLe r (b' i) with
        | isTrue hge =>
          exfalso
          apply hinc.1
          intro j
          simp only [T, setCoord]
          split
          · next h =>
            have hj : j = i := Fin.ext h
            subst hj; exact hge
          · exact hb_lt_b'.1 j
        | isFalse hlt => exact Nat.lt_of_not_ge hlt
      -- Because T < d', necessarily r = T i ≤ d' i!
      have hd'i_ge : r ≤ d' i := by
        have h : setCoord b i r i ≤ d' i := hTd'.1 i
        rw [setCoord_self] at h
        exact h
      have hrank_lt : sumFin n b < sumFin n b' := gridLt_implies_sum_lt hb_lt_b'
      have hstep : sumFin n b + (k + 1) ≤ sumFin n b' + k := by
        rw [Nat.add_succ, ← Nat.succ_add]
        exact Nat.add_le_add_right hrank_lt k
      have hnext : sumFin n (fun j => dims j - 1) ≤ sumFin n b' + k :=
        Nat.le_trans hk hstep
      exact ih b' d' hb'F hd'F hb'd' hb'i_lt hd'i_ge hnext
