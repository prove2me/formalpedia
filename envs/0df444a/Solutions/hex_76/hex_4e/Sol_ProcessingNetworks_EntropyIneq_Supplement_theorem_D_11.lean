-- Prove2me | solution 1 for ProcessingNetworks.EntropyIneq.Supplement.theorem_D_11
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:15:05.513594+00:00
-- url     : https://prove2.me/submissions/6711e2b2-bebf-49c3-aeac-80b8b4202339

import Mathlib
import Definitions.hex_41.hex_ff.Def_ProcessingNetworks_EntropyIneq_Supplement_RegularCTMC
import Definitions.hex_d8.hex_1d.Def_ProcessingNetworks_CTMCFoster_IsInvariantMeasure
import Definitions.hex_f9.hex_f4.Def_ProcessingNetworks_Stability_StabilityConditions

open ProcessingNetworks
open ProcessingNetworks.EntropyIneq
open ProcessingNetworks.EntropyIneq.Supplement

open MatrixAnalytic.ProductForm

/-- **Theorem D.11.** An irreducible recurrent regular generator has a nonzero invariant measure,
unique up to multiplication by a nonnegative constant.

Dai & Harrison, *Processing Networks* (pre-publication draft 2020-4-2, spnbook.org),
Theorem D.11, p.291 (PDF 307).

**Formalization Note** A measure is the book's nonnegative real vector, not necessarily normalized.
The distinguished invariant measure is required to be nonzero. The uniqueness clause also covers
the zero invariant measure, with scalar `c = 0`. Recurrence and irreducibility are those of the
jump chain, exactly as in Definitions D.7 and D.10. -/
theorem solution {S : Type*} [Countable S] [DecidableEq S]
    (M : RegularCTMC S)
    (hirr : ProcessingNetworks.Stability.Irreducible
      (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator))
    (hrec : ∀ i, ProcessingNetworks.Stability.Recurrent
      (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator) i) :
    ∃ η : S → ℝ,
      (∀ i, 0 ≤ η i) ∧ η ≠ 0 ∧
      ProcessingNetworks.CTMCFoster.IsInvariantMeasure M.generator η ∧
      ∀ η' : S → ℝ, (∀ i, 0 ≤ η' i) →
        ProcessingNetworks.CTMCFoster.IsInvariantMeasure M.generator η' →
        ∃ c : ℝ, 0 ≤ c ∧ η' = fun i => c * η i := by
          classical
          have hG : IsGeneratorC M.generator := M.isGenerator
          set P := ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator with hPdef
          have hq : ∀ x, 0 < holdRate M.generator x := fun x => neg_pos.mpr (hG.2.1 x)
          have hJnn : ∀ x y, 0 ≤ jumpP M.generator x y := by
            intro x y; unfold jumpP; split_ifs with h
            · exact le_rfl
            · exact div_nonneg (hG.1 x y (Ne.symm h)) (hq x).le
          have hPapp : ∀ x y, P x y = ENNReal.ofReal (jumpP M.generator x y) := fun x y => rfl
          have hdecomp : ∀ (η : S → ℝ) x y, η x * M.generator x y
              = η x * holdRate M.generator x * jumpP M.generator x y
                - (if x = y then η y * holdRate M.generator y else 0) := by
            intro η x y
            by_cases h : x = y
            · subst h; simp [jumpP, holdRate]
            · have h' : y ≠ x := Ne.symm h
              simp only [jumpP, h', h, if_false, sub_zero]
              field_simp [(hq x).ne']
          have key : ∀ η : S → ℝ, ProcessingNetworks.CTMCFoster.IsInvariantMeasure M.generator η ↔
              ∀ y, HasSum (fun x => η x * holdRate M.generator x * jumpP M.generator x y)
                (η y * holdRate M.generator y) := by
            intro η
            constructor
            · intro h y
              have := (h y).add (hasSum_ite_eq y (η y * holdRate M.generator y))
              rw [zero_add] at this
              convert this using 1
              funext x; rw [hdecomp η x y]; ring
            · intro h y
              have := (h y).sub (hasSum_ite_eq y (η y * holdRate M.generator y))
              rw [sub_self] at this
              have e : (fun x => η x * M.generator x y) = (fun x => η x * holdRate M.generator x *
                  jumpP M.generator x y - (if x = y then η y * holdRate M.generator y else 0)) :=
                funext fun x => hdecomp η x y
              rw [e]; exact this
          obtain ⟨x0, -⟩ := M.initial.support_nonempty
          obtain ⟨T, hTdef⟩ : ∃ T : ℕ → S → ENNReal,
              T = fun n y => ProcessingNetworks.Stability.tabooProb P x0 n y := ⟨_, rfl⟩
          have hT0 : ∀ y, T 0 y = if y = x0 then 1 else 0 := by
            intro y; simp only [hTdef, ProcessingNetworks.Stability.tabooProb]; first | rfl | (split_ifs <;> rfl)
          have hTs : ∀ n y, T (n+1) y = if y = x0 then 0 else ∑' z, T n z * P z y := by
            intro n y; simp only [hTdef, ProcessingNetworks.Stability.tabooProb]; first | rfl | (split_ifs <;> rfl)
          obtain ⟨m, hmdef⟩ : ∃ m : S → ENNReal, m = fun y => ∑' n, T n y := ⟨_, rfl⟩
          have hm0 : m x0 = 1 := by
            simp only [hmdef]
            rw [tsum_eq_single 0]
            · simp [hT0]
            · intro n hn
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
              simp [hTs]
          have hinv : ∀ y, ∑' z, m z * P z y = m y := by
            intro y
            have e : ∑' z, m z * P z y = ∑' n, ∑' z, T n z * P z y := by
              simp only [hmdef]
              simp_rw [← ENNReal.tsum_mul_right]
              exact ENNReal.tsum_comm
            rw [e]
            by_cases hy : y = x0
            · subst hy
              rw [hm0]
              have := hrec y
              unfold ProcessingNetworks.Stability.Recurrent
                ProcessingNetworks.Stability.firstReturnProb at this
              rw [hTdef]; exact this
            · simp only [hmdef]
              conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
              rw [hT0, if_neg hy, zero_add]
              congr 1; funext n; rw [hTs, if_neg hy]
          have hfin : ∀ y, m y ≠ ⊤ := by
            have : ∀ n z, 0 < ProcessingNetworks.Stability.stepIter P n z x0 → m z ≠ ⊤ := by
              intro n
              induction n with
              | zero =>
                intro z hz
                simp [ProcessingNetworks.Stability.stepIter, PMF.pure_apply] at hz
                have hz' : x0 = z := by
                  by_contra hne; rw [if_neg hne] at hz; exact lt_irrefl _ hz
                subst hz'; rw [hm0]; exact ENNReal.one_ne_top
              | succ n ih =>
                intro z hz
                have e : ProcessingNetworks.Stability.stepIter P (n+1) z x0
                    = ∑' w, P z w * ProcessingNetworks.Stability.stepIter P n w x0 := by
                  rw [ProcessingNetworks.Stability.stepIter, PMF.bind_apply]
                obtain ⟨w, hw⟩ : ∃ w, P z w * ProcessingNetworks.Stability.stepIter P n w x0 ≠ 0 := by
                  by_contra hcon
                  push Not at hcon
                  rw [e, ENNReal.tsum_eq_zero.mpr hcon] at hz
                  exact lt_irrefl _ hz
                have h1 := ih w (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw))
                have hPzw := left_ne_zero_of_mul hw
                have hle : m z * P z w ≤ m w := (hinv w) ▸ ENNReal.le_tsum z
                intro htop
                rw [htop, ENNReal.top_mul hPzw] at hle
                exact h1 (top_le_iff.mp hle)
            intro y
            obtain ⟨n, hn⟩ := hirr y x0
            exact this n y hn
          refine ⟨fun y => (m y).toReal / holdRate M.generator y, ?_, ?_, ?_, ?_⟩
          · intro i; exact div_nonneg ENNReal.toReal_nonneg (hq i).le
          · intro h
            have := congrFun h x0
            simp only [hm0, ENNReal.toReal_one, Pi.zero_apply] at this
            exact (one_div_pos.mpr (hq x0)).ne' (by simpa using this)
          · rw [key]
            intro y
            have hs : HasSum (fun x => (m x * P x y).toReal) (∑' x, m x * P x y).toReal := by
              rw [ENNReal.tsum_toReal_eq (f := fun x => m x * P x y)
                (fun x => ENNReal.mul_ne_top (hfin x) (PMF.apply_ne_top _ _))]
              exact (ENNReal.summable_toReal (by rw [hinv y]; exact hfin y)).hasSum
            rw [hinv y] at hs
            convert hs using 1
            · funext x
              rw [ENNReal.toReal_mul, hPapp, ENNReal.toReal_ofReal (hJnn x y),
                div_mul_cancel₀ _ (hq x).ne']
            · rw [div_mul_cancel₀ _ (hq y).ne']
          · intro η' hη' hinv'
            have h := (key η').mp hinv'
            obtain ⟨ν, hνdef⟩ : ∃ ν : S → ENNReal,
                ν = fun x => ENNReal.ofReal (η' x * holdRate M.generator x) := ⟨_, rfl⟩
            have hνinv : ∀ y, ∑' z, ν z * P z y = ν y := by
              intro y
              have hnn : ∀ x, 0 ≤ η' x * holdRate M.generator x * jumpP M.generator x y :=
                fun x => mul_nonneg (mul_nonneg (hη' x) (hq x).le) (hJnn x y)
              calc ∑' z, ν z * P z y
                  = ∑' z, ENNReal.ofReal (η' z * holdRate M.generator z * jumpP M.generator z y) := by
                    congr 1; funext z
                    simp only [hνdef]
                    rw [hPapp, ENNReal.ofReal_mul (mul_nonneg (hη' z) (hq z).le)]
                _ = ENNReal.ofReal (∑' z, η' z * holdRate M.generator z * jumpP M.generator z y) :=
                    (ENNReal.ofReal_tsum_of_nonneg hnn (h y).summable).symm
                _ = ν y := by rw [(h y).tsum_eq, hνdef]
            have hνfin : ∀ x, ν x ≠ ⊤ := fun x => by rw [hνdef]; exact ENNReal.ofReal_ne_top
            obtain ⟨c, hc⟩ : ∃ c, c = ν x0 := ⟨_, rfl⟩
            have hge : ∀ y, c * m y ≤ ν y := by
              have hN : ∀ N y, c * ∑ n ∈ Finset.range N, T n y ≤ ν y := by
                intro N
                induction N with
                | zero => intro y; simp
                | succ N ih =>
                  intro y
                  rw [Finset.sum_range_succ']
                  by_cases hy : y = x0
                  · subst hy
                    simp [hTs, hT0, hc]
                  · simp only [hTs, hy, if_false, hT0, add_zero]
                    calc c * ∑ n ∈ Finset.range N, ∑' z, T n z * P z y
                        = ∑' z, (c * ∑ n ∈ Finset.range N, T n z) * P z y := by
                          rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
                            ← ENNReal.tsum_mul_left]
                          congr 1; funext z
                          rw [mul_assoc, Finset.sum_mul]
                      _ ≤ ∑' z, ν z * P z y := ENNReal.tsum_le_tsum (fun z => by gcongr; exact ih z)
                      _ = ν y := hνinv y
              intro y
              simp only [hmdef]
              rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
              exact iSup_le (fun N => hN N y)
            obtain ⟨ρ, hρdef⟩ : ∃ ρ : S → ENNReal, ρ = fun y => ν y - c * m y := ⟨_, rfl⟩
            have hρ : ∀ y, ν y = c * m y + ρ y := fun y => by
              rw [hρdef]; exact (add_tsub_cancel_of_le (hge y)).symm
            have hρinv : ∀ y, ∑' z, ρ z * P z y = ρ y := by
              intro y
              have e1 : ν y = c * m y + ∑' z, ρ z * P z y := by
                calc ν y = ∑' z, ν z * P z y := (hνinv y).symm
                  _ = ∑' z, (c * (m z * P z y) + ρ z * P z y) := by
                      congr 1; funext z; rw [hρ z]; ring
                  _ = c * ∑' z, m z * P z y + ∑' z, ρ z * P z y := by
                      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
                  _ = _ := by rw [hinv y]
              have hne : c * m y ≠ ⊤ := ENNReal.mul_ne_top (by rw [hc]; exact hνfin x0) (hfin y)
              exact ((ENNReal.add_right_inj hne).mp (e1.symm.trans (hρ y)))
            have hρ0 : ρ x0 = 0 := by simp [hρdef, hm0, hc]
            have hρz : ∀ y, ρ y = 0 := by
              have : ∀ n z, 0 < ProcessingNetworks.Stability.stepIter P n z x0 → ρ z = 0 := by
                intro n
                induction n with
                | zero =>
                  intro z hz
                  simp [ProcessingNetworks.Stability.stepIter, PMF.pure_apply] at hz
                  have hz' : x0 = z := by
                    by_contra hne; rw [if_neg hne] at hz; exact lt_irrefl _ hz
                  subst hz'; exact hρ0
                | succ n ih =>
                  intro z hz
                  have e : ProcessingNetworks.Stability.stepIter P (n+1) z x0
                      = ∑' w, P z w * ProcessingNetworks.Stability.stepIter P n w x0 := by
                    rw [ProcessingNetworks.Stability.stepIter, PMF.bind_apply]
                  obtain ⟨w, hw⟩ : ∃ w, P z w * ProcessingNetworks.Stability.stepIter P n w x0 ≠ 0 := by
                    by_contra hcon
                    push Not at hcon
                    rw [e, ENNReal.tsum_eq_zero.mpr hcon] at hz
                    exact lt_irrefl _ hz
                  have h1 := ih w (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw))
                  have hPzw := left_ne_zero_of_mul hw
                  have hle : ρ z * P z w ≤ ρ w := (hρinv w) ▸ ENNReal.le_tsum z
                  rw [h1, nonpos_iff_eq_zero, mul_eq_zero] at hle
                  exact hle.resolve_right hPzw
              intro y
              obtain ⟨n, hn⟩ := hirr y x0
              exact this n y hn
            refine ⟨c.toReal, ENNReal.toReal_nonneg, ?_⟩
            funext i
            have hi : ν i = c * m i := by rw [hρ i, hρz i, add_zero]
            have hi' := congrArg ENNReal.toReal hi
            rw [ENNReal.toReal_mul] at hi'
            simp only [hνdef] at hi'
            rw [ENNReal.toReal_ofReal (mul_nonneg (hη' i) (hq i).le)] at hi'
            field_simp [(hq i).ne']
            linarith [hi']
