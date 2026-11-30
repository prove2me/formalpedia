-- Prove2me | solution 1 for GenuineP5RectangleDisconnection.genuine_p5_six_word_rectangle_disconnection
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T16:57:37.421313+00:00
-- url     : https://prove2.me/submissions/13efc81c-b7be-4848-a45a-2b86a1edcf18

import Definitions.hex_33.hex_08.Def_T69LegacyP5Fiber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open GenuineP5RectangleDisconnection

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem lambda_mem (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ (1 : ℝ) / 3) :
    lambda t ∈ Fiber := by
  change targetLawFiber (lambda t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨i, j⟩ _
    fin_cases i <;> fin_cases j <;> norm_num [lambda] <;> linarith
  · intro ⟨i, j⟩ h
    fin_cases i <;> fin_cases j
    all_goals norm_num [IsGenuine] at h
    all_goals norm_num [lambda]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [lambda, Fin.ext_iff, Fin.succ] <;> ring
  · intro i
    fin_cases i <;>
      simp only [stage4Mass, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [lambda, Fin.ext_iff, Fin.succ] <;> ring
  · intro j
    fin_cases j <;>
      simp only [stage5Mass, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [lambda, Fin.ext_iff, Fin.succ] <;> ring

private theorem fiber_parameter (p : Law) (hp : p ∈ Fiber) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (1 : ℝ) / 3 ∧ p = lambda t := by
  change targetLawFiber p at hp
  rcases hp with ⟨hnonneg, hillegal, _, hrow, hcol⟩
  have hnonneg_all (w : Word) : 0 ≤ p w := by
    by_cases h : IsGenuine w
    · exact hnonneg w h
    · rw [hillegal w h]
  have d00 : p (0, 0) = 0 := hillegal (0, 0) (by norm_num [IsGenuine])
  have d11 : p (1, 1) = 0 := hillegal (1, 1) (by norm_num [IsGenuine])
  have d22 : p (2, 2) = 0 := hillegal (2, 2) (by norm_num [IsGenuine])
  have c3 := hcol 3
  have c4 := hcol 4
  have c5 := hcol 5
  simp only [stage5Mass, Fin.sum_univ_succ, Fin.sum_univ_zero] at c3 c4 c5
  norm_num at c3 c4 c5
  have z03 : p (0, 3) = 0 := by linarith [hnonneg_all (0, 3), hnonneg_all (1, 3), hnonneg_all (2, 3)]
  have z13 : p (1, 3) = 0 := by linarith [hnonneg_all (0, 3), hnonneg_all (1, 3), hnonneg_all (2, 3)]
  have z23 : p (2, 3) = 0 := by linarith [hnonneg_all (0, 3), hnonneg_all (1, 3), hnonneg_all (2, 3)]
  have z04 : p (0, 4) = 0 := by linarith [hnonneg_all (0, 4), hnonneg_all (1, 4), hnonneg_all (2, 4)]
  have z14 : p (1, 4) = 0 := by linarith [hnonneg_all (0, 4), hnonneg_all (1, 4), hnonneg_all (2, 4)]
  have z24 : p (2, 4) = 0 := by linarith [hnonneg_all (0, 4), hnonneg_all (1, 4), hnonneg_all (2, 4)]
  have z05 : p (0, 5) = 0 := by linarith [hnonneg_all (0, 5), hnonneg_all (1, 5), hnonneg_all (2, 5)]
  have z15 : p (1, 5) = 0 := by linarith [hnonneg_all (0, 5), hnonneg_all (1, 5), hnonneg_all (2, 5)]
  have z25 : p (2, 5) = 0 := by linarith [hnonneg_all (0, 5), hnonneg_all (1, 5), hnonneg_all (2, 5)]
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have c0 := hcol 0
  have c1 := hcol 1
  have c2 := hcol 2
  simp only [stage4Mass, Fin.sum_univ_succ, Fin.sum_univ_zero] at r0 r1 r2
  simp only [stage5Mass, Fin.sum_univ_succ, Fin.sum_univ_zero] at c0 c1 c2
  norm_num at r0 r1 r2 c0 c1 c2
  change p (0, 0) + (p (0, 1) + (p (0, 2) + (p (0, 3) + (p (0, 4) + p (0, 5))))) = (1 : ℝ) / 3 at r0
  change p (1, 0) + (p (1, 1) + (p (1, 2) + (p (1, 3) + (p (1, 4) + p (1, 5))))) = (1 : ℝ) / 3 at r1
  change p (2, 0) + (p (2, 1) + (p (2, 2) + (p (2, 3) + (p (2, 4) + p (2, 5))))) = (1 : ℝ) / 3 at r2
  have e02 : p (0, 2) = (1 : ℝ) / 3 - p (0, 1) := by linarith
  have e10 : p (1, 0) = (1 : ℝ) / 3 - p (0, 1) := by linarith
  have e12 : p (1, 2) = p (0, 1) := by linarith
  have e20 : p (2, 0) = p (0, 1) := by linarith
  have e21 : p (2, 1) = (1 : ℝ) / 3 - p (0, 1) := by linarith
  refine ⟨p (0, 1), hnonneg_all (0, 1), ?_, ?_⟩
  · linarith [hnonneg_all (0, 2)]
  · funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [lambda, Fin.ext_iff, Fin.succ] <;>
      first | exact d00 | exact d11 | exact d22
            | exact z03 | exact z13 | exact z23 | exact z04 | exact z14 | exact z24
            | exact z05 | exact z15 | exact z25
            | exact e02 | exact e10 | exact e12 | exact e20 | exact e21

private abbrev LowWord := Fin 3 × Fin 3

private def incidence (a b : Fin 3) : ℕ := if a = b then 1 else 0

private theorem no_low_rectangle :
    ∀ a b c d : LowWord,
      a.1 ≠ a.2 → b.1 ≠ b.2 → c.1 ≠ c.2 → d.1 ≠ d.2 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ i : Fin 3, incidence a.1 i + incidence d.1 i =
        incidence b.1 i + incidence c.1 i) →
      (∀ i : Fin 3, incidence a.2 i + incidence d.2 i =
        incidence b.2 i + incidence c.2 i) → False := by
  decide
private theorem lambda_zero_high (t : ℝ) (i : InitialEdge) (j : P4Edge)
    (hj : 3 ≤ j.val) : lambda t (i, j) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [lambda] at *

private theorem rectangle_step_eq (p q : Law) (h : RectangleMove p q) : p = q := by
  rcases h with ⟨hp, hq, a, b, c, d, r, hab, hac, had, hbc, hbd, hcd,
    hga, hgb, hgc, hgd, hinc, hupdate⟩
  obtain ⟨tp, htp0, htp1, rfl⟩ := fiber_parameter p hp
  obtain ⟨tq, htq0, htq1, rfl⟩ := fiber_parameter q hq
  have ha := hupdate a
  have hb := hupdate b
  have hc := hupdate c
  have hd := hupdate d
  simp [wordIndicator, hab, hac, had] at ha
  simp [wordIndicator, hab.symm, hbc, hbd] at hb
  simp [wordIndicator, hac.symm, hbc.symm, hcd] at hc
  simp [wordIndicator, had.symm, hbd.symm, hcd.symm] at hd
  have hr : r = 0 := by
    by_cases haH : 3 ≤ a.2.val
    · have hpz := lambda_zero_high tp a.1 a.2 haH
      have hqz := lambda_zero_high tq a.1 a.2 haH
      rw [hpz, hqz] at ha
      linarith
    · by_cases hbH : 3 ≤ b.2.val
      · have hpz := lambda_zero_high tp b.1 b.2 hbH
        have hqz := lambda_zero_high tq b.1 b.2 hbH
        rw [hpz, hqz] at hb
        linarith
      · by_cases hcH : 3 ≤ c.2.val
        · have hpz := lambda_zero_high tp c.1 c.2 hcH
          have hqz := lambda_zero_high tq c.1 c.2 hcH
          rw [hpz, hqz] at hc
          linarith
        · by_cases hdH : 3 ≤ d.2.val
          · have hpz := lambda_zero_high tp d.1 d.2 hdH
            have hqz := lambda_zero_high tq d.1 d.2 hdH
            rw [hpz, hqz] at hd
            linarith
          · have lowa : a.2.val < 3 := Nat.lt_of_not_ge haH
            have lowb : b.2.val < 3 := Nat.lt_of_not_ge hbH
            have lowc : c.2.val < 3 := Nat.lt_of_not_ge hcH
            have lowd : d.2.val < 3 := Nat.lt_of_not_ge hdH
            have hdiagA : a.1.val ≠ a.2.val := by
              intro heq
              have hval : a.1.val = a.2.val := heq
              simp [IsGenuine, hval] at hga
              rcases hga with ⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;> linarith [lowa]
            have hdiagB : b.1.val ≠ b.2.val := by
              intro heq
              have hval : b.1.val = b.2.val := heq
              simp [IsGenuine, hval] at hgb
              rcases hgb with ⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;> linarith [lowb]
            have hdiagC : c.1.val ≠ c.2.val := by
              intro heq
              have hval : c.1.val = c.2.val := heq
              simp [IsGenuine, hval] at hgc
              rcases hgc with ⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;> linarith [lowc]
            have hdiagD : d.1.val ≠ d.2.val := by
              intro heq
              have hval : d.1.val = d.2.val := heq
              simp [IsGenuine, hval] at hgd
              rcases hgd with ⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;> linarith [lowd]
            let aa : LowWord := (a.1, ⟨a.2.val, lowa⟩)
            let bb : LowWord := (b.1, ⟨b.2.val, lowb⟩)
            let cc : LowWord := (c.1, ⟨c.2.val, lowc⟩)
            let dd : LowWord := (d.1, ⟨d.2.val, lowd⟩)
            have hdiag_a : aa.1 ≠ aa.2 := by
              intro heq
              apply hdiagA
              simpa [aa] using congrArg Fin.val heq
            have hdiag_b : bb.1 ≠ bb.2 := by
              intro heq
              apply hdiagB
              simpa [bb] using congrArg Fin.val heq
            have hdiag_c : cc.1 ≠ cc.2 := by
              intro heq
              apply hdiagC
              simpa [cc] using congrArg Fin.val heq
            have hdiag_d : dd.1 ≠ dd.2 := by
              intro heq
              apply hdiagD
              simpa [dd] using congrArg Fin.val heq
            have hneq_ab : aa ≠ bb := by
              intro hh
              apply hab
              apply Prod.ext
              · simpa [aa, bb] using congrArg Prod.fst hh
              · apply Fin.ext
                simpa [aa, bb] using congrArg (fun z : LowWord => z.2.val) hh
            have hneq_ac : aa ≠ cc := by
              intro hh
              apply hac
              apply Prod.ext
              · simpa [aa, cc] using congrArg Prod.fst hh
              · apply Fin.ext
                simpa [aa, cc] using congrArg (fun z : LowWord => z.2.val) hh
            have hneq_ad : aa ≠ dd := by
              intro hh
              apply had
              apply Prod.ext
              · simpa [aa, dd] using congrArg Prod.fst hh
              · apply Fin.ext
                simpa [aa, dd] using congrArg (fun z : LowWord => z.2.val) hh
            have hneq_bc : bb ≠ cc := by
              intro hh
              apply hbc
              apply Prod.ext
              · simpa [bb, cc] using congrArg Prod.fst hh
              · apply Fin.ext
                simpa [bb, cc] using congrArg (fun z : LowWord => z.2.val) hh
            have hneq_bd : bb ≠ dd := by
              intro hh
              apply hbd
              apply Prod.ext
              · simpa [bb, dd] using congrArg Prod.fst hh
              · apply Fin.ext
                simpa [bb, dd] using congrArg (fun z : LowWord => z.2.val) hh
            have hneq_cd : cc ≠ dd := by
              intro hh
              apply hcd
              apply Prod.ext
              · simpa [cc, dd] using congrArg Prod.fst hh
              · apply Fin.ext
                simpa [cc, dd] using congrArg (fun z : LowWord => z.2.val) hh
            have hrow (i : Fin 3) :
                incidence aa.1 i + incidence dd.1 i =
                  incidence bb.1 i + incidence cc.1 i := by
              have hi := hinc (Sum.inl i)
              have hreal :
                  (if aa.1 = i then (1 : ℝ) else 0) +
                    (if dd.1 = i then (1 : ℝ) else 0) =
                  (if bb.1 = i then (1 : ℝ) else 0) +
                    (if cc.1 = i then (1 : ℝ) else 0) := by
                simpa [wordIncidence, aa, bb, cc, dd, eq_comm] using hi
              exact_mod_cast hreal
            have hcol (i : Fin 3) :
                incidence aa.2 i + incidence dd.2 i =
                  incidence bb.2 i + incidence cc.2 i := by
              let i6 : P4Edge := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
              have hi := hinc (Sum.inr i6)
              have hreal :
                  (if aa.2 = i then (1 : ℝ) else 0) +
                    (if dd.2 = i then (1 : ℝ) else 0) =
                  (if bb.2 = i then (1 : ℝ) else 0) +
                    (if cc.2 = i then (1 : ℝ) else 0) := by
                simpa [wordIncidence, aa, bb, cc, dd, i6, eq_comm, Fin.ext_iff] using hi
              exact_mod_cast hreal
            have hfalse := no_low_rectangle aa bb cc dd
              hdiag_a hdiag_b hdiag_c hdiag_d hneq_ab hneq_ac hneq_ad hneq_bc hneq_bd hneq_cd
              hrow hcol
            exact False.elim hfalse
  funext w
  simpa [hr] using (hupdate w).symm
private theorem rectangle_path_eq {x y : Law}
    (hpath : Relation.ReflTransGen RectangleMove x y) : x = y := by
  induction hpath with
  | refl => rfl
  | tail hpath hstep ih =>
    exact ih.trans (rectangle_step_eq _ _ hstep)

theorem solution :
    Fiber = ParameterizedFiber ∧
      (∃ p q : Law, p ∈ Fiber ∧ q ∈ Fiber ∧ p ≠ q) ∧
      ¬ Relation.ReflTransGen RectangleMove endpointPlus endpointMinus := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    change p ∈ Fiber ↔ p ∈ ParameterizedFiber
    constructor
    · intro hp
      exact fiber_parameter p hp
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact lambda_mem t ht0 ht1
  · refine ⟨endpointPlus, endpointMinus, ?_, ?_, ?_⟩
    · exact lambda_mem _ (by norm_num) (by norm_num)
    · exact lambda_mem _ (by norm_num) (by norm_num)
    · intro heq
      have hval := congrFun heq (0, 1)
      norm_num [endpointPlus, endpointMinus, lambda] at hval
  · intro hpath
    have hEq := rectangle_path_eq hpath
    have hval := congrFun hEq (0, 1)
    norm_num [endpointPlus, endpointMinus, lambda] at hval
