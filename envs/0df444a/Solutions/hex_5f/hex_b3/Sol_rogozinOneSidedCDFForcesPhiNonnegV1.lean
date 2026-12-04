-- Prove2me | solution 1 for rogozinOneSidedCDFForcesPhiNonnegV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:18:48.154494+00:00
-- url     : https://prove2.me/submissions/a741c020-a250-4be5-90de-3df71a5d268c

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

private lemma rbPhiIntNonneg (p y : ℝ) :
    0 ≤ ∫ t in Ioc (0:ℝ) y, t ^ (-p) / (1+t) := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact div_nonneg (Real.rpow_nonneg (mem_Ioc.mp ht).1.le _) (by linarith [(mem_Ioc.mp ht).1])

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ) (p : ℝ)
    (hOne : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y →
       P {w | let tau := firstUpOfOne X x w
         tau ≠ ⊤ ∧ x + X (tau.untopD 0) w ≤ 1 + y} =
           if x = 1 then 1 else ENNReal.ofReal (rogozinPhi p (y / (1 - x)))) :
    ∀ y : ℝ, 0 ≤ rogozinPhi p y := by
  let c := Real.sin (Real.pi*p) / Real.pi
  have hc : 0 ≤ c := by
    by_contra! hneg
    have hZero (y : ℝ) : ENNReal.ofReal (rogozinPhi p y) = 0 := by
      unfold rogozinPhi
      split
      · exact ENNReal.ofReal_zero
      · exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (rbPhiIntNonneg p y))
    let F (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ)+1)
    let E (n m : ℕ) : Set Ω := {w | let tau := firstUpOfOne X (F n) w
      tau ≠ ⊤ ∧ F n + X (tau.untopD 0) w ≤ 1 + (m : ℝ)}
    have hF (n : ℕ) : F n < 1 := sub_lt_self _ (one_div_pos.mpr (by positivity))
    have he (n m : ℕ) : P (E n m) = 0 := by
      exact ((hOne (F n) (m : ℝ) (hF n).le (by positivity)).trans
        ((if_neg (hF n).ne).trans (hZero _)))
    have hUnion : P (⋃ n : ℕ, ⋃ m : ℕ, E n m) = 0 :=
      measure_iUnion_null fun n => measure_iUnion_null (he n)
    let A : Set Ω := {w | let tau := firstUpOfOne X 1 w
      tau ≠ ⊤ ∧ 1 + X (tau.untopD 0) w ≤ 1 + 0}
    have hA : P A = 1 := by
      exact (hOne 1 0 le_rfl (by norm_num)).trans (if_pos rfl)
    have hsub : A ⊆ ⋃ n : ℕ, ⋃ m : ℕ, E n m := by
      intro w hw
      have hu : firstUpOfOne X 1 w ≠ ⊤ := hw.1
      have hnemp : {t : NNReal | 0 < t ∧ 1 < 1 + X t w}.Nonempty := by
        by_contra hh
        rw [firstUpOfOne, Set.not_nonempty_iff_eq_empty.mp hh, Set.image_empty, sInf_empty] at hu
        exact hu rfl
      obtain ⟨t,ht,hXt⟩ := hnemp
      have hXt0 : 0 < X t w := by linarith
      obtain ⟨n,hn⟩ := exists_nat_gt (1/(X t w))
      have hN : 0 < (n : ℝ)+1 := by positivity
      have ha : 1 < F n + X t w := by
        dsimp [F]
        have hn' : 1/(X t w) < (n : ℝ)+1 := by linarith
        have hprod : 1 < ((n : ℝ)+1) * X t w := by
          simpa only [mul_comm] using (div_lt_iff₀ hXt0).mp hn'
        have hbound : 1/((n : ℝ)+1) < X t w := (div_lt_iff₀ hN).mpr (by simpa only [mul_comm] using hprod)
        linarith
      have hfin : firstUpOfOne X (F n) w ≠ ⊤ := by
        apply ne_top_of_le_ne_top (WithTop.coe_ne_top)
        exact sInf_le (Set.mem_image_of_mem _ ⟨ht,ha⟩)
      obtain ⟨m,hm⟩ := exists_nat_gt (F n + X ((firstUpOfOne X (F n) w).untopD 0) w)
      exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨m,⟨hfin,by linarith⟩⟩⟩
    have hh := measure_mono (μ := P) hsub
    rw [hA,hUnion] at hh
    exact (by simpa using hh)
  intro y
  unfold rogozinPhi
  split
  · exact le_rfl
  · exact mul_nonneg hc (rbPhiIntNonneg p y)
