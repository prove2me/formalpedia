-- Prove2me | solution 1 for FBMStrongSim.RecordBreak.Supplement.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:57:01.021631+00:00
-- url     : https://prove2.me/submissions/67ec7fd8-eb59-4a3f-b14b-a243c8b09715

import Mathlib
import Definitions.hex_ed.hex_49.Def_FBMStrongSim_RecordBreak_Supplement_HolderModel
import Definitions.hex_99.hex_ed.Def_FBMStrongSim_RecordBreak_Supplement_YoungModel
import Definitions.hex_d0.hex_4e.Def_FBMStrongSim_RecordBreak_Supplement_EulerModel
import Definitions.hex_fe.hex_db.Def_FBMStrongSim_RecordBreak_Supplement_GridHolderModel
import Definitions.hex_2d.hex_b5.Def_FBMStrongSim_RecordBreak_Supplement_YoungConstants

open FBMStrongSim
open FBMStrongSim.RecordBreak
open FBMStrongSim.RecordBreak.Supplement

open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 0

/-- Lemma 5.7 (p.31): existence, and estimates for every Young solution. -/
theorem solution {d h : ℕ} (hd : 0 < d) (hh : 0 < h) {alpha C F0 F1 F2 : ℝ}
    (ha : 1 / 2 < alpha) (ha1 : alpha ≤ 1) (hC : 0 < C)
    {f : Field d h} (hf : CoefficientBounds f F0 F1 F2)
    {x : ℝ → Vec h} (hx : HolderBound alpha C x)
    (y0 : Vec d) :
    (∃ y : ℝ → Vec d, YoungSolution alpha f x y0 y) ∧
    (∀ y : ℝ → Vec d, YoungSolution alpha f x y0 y →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s < t →
        ‖y t - y s‖ ≤ Gstar1 d h alpha C F0 F1 * (t - s) ^ alpha ∧
        ‖y t - y s - f (y s) (x t - x s)‖ ≤
          Gstar2 d h alpha C F0 F1 * (t - s) ^ (2 * alpha)) := by
            all_goals
            classical
            have hF0 := hf.pos0
            have hF1 := hf.pos1
            have ha0 : 0 < alpha := by linarith
            have hK : 1 ≤ youngK alpha := by
              unfold youngK
              have : 0 ≤ ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ (-2 * alpha) :=
                tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
              linarith
            have hK0 : 0 < youngK alpha := lt_of_lt_of_le zero_lt_one hK
            have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
            have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
            let N : ℕ := ⌈(2 * d * h * C * youngK alpha * F1) ^ (1 / alpha)⌉₊
            have hN : 0 < N := by
              dsimp [N]
              apply Nat.ceil_pos.mpr
              apply Real.rpow_pos_of_pos
              positivity
            have hNR : 1 ≤ (N : ℝ) := by exact_mod_cast hN
            have hG : 2 * h * F0 * C ≤ Gstar1 d h alpha C F0 F1 := by
              have hp : 1 ≤ (N : ℝ) ^ (1 - alpha) :=
                Real.one_le_rpow hNR (by linarith)
              change 2 * h * F0 * C ≤ 2 * h * (N : ℝ) ^ (1 - alpha) * F0 * C
              calc
                _ = 2 * h * 1 * F0 * C := by ring
                _ ≤ _ := by gcongr
            have hG0 : 0 < Gstar1 d h alpha C F0 F1 := by
              exact lt_of_lt_of_le (by positivity) hG
            have hG20 : 0 < Gstar2 d h alpha C F0 F1 := by
              unfold Gstar2
              positivity
            have hxholder : HolderOnWith (NNReal.mk C hC.le) (NNReal.mk alpha ha0.le) x (Set.Icc (0 : ℝ) 1) := by
              intro s hs t ht
              rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq]
              simp only [dist_eq_norm, Real.norm_eq_abs]
              change ENNReal.ofReal ‖x s - x t‖ ≤
                ENNReal.ofReal C * ENNReal.ofReal |s - t| ^ alpha
              rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ha0.le,
                ← ENNReal.ofReal_mul hC.le]
              apply ENNReal.ofReal_le_ofReal
              change ‖x s - x t‖ ≤ C * |s - t| ^ alpha
              rcases lt_trichotomy s t with hst | rfl | hts
              · simpa [norm_sub_rev, abs_of_neg (sub_neg.mpr hst)] using hx s hs t ht hst
              · simp [Real.zero_rpow ha0.ne']
              · simpa [abs_of_pos (sub_pos.mpr hts)] using hx t ht s hs hts
            have hxcont : ContinuousOn x (Set.Icc (0 : ℝ) 1) :=
              hxholder.continuousOn ha0
            have hmat : ∀ {m n : ℕ} (L : Vec m →L[ℝ] Vec n) (B : ℝ),
                0 ≤ B → (∀ i j, |L (basisVec j) i| ≤ B) → ‖L‖ ≤ m * B := by
              intro m n L B hB hb
              apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
              intro v
              have hv : v = ∑ j : Fin m, v j • basisVec j := by
                ext j
                simp [basisVec, Finset.sum_apply, Pi.single_apply]
              calc
                ‖L v‖ = ‖∑ j : Fin m, v j • L (basisVec j)‖ := by
                  conv_lhs => rw [hv]
                  simp
                _ ≤ ∑ j : Fin m, ‖v j • L (basisVec j)‖ := norm_sum_le _ _
                _ ≤ ∑ j : Fin m, ‖v‖ * B := by
                  apply Finset.sum_le_sum
                  intro j _
                  rw [norm_smul]
                  apply mul_le_mul (norm_le_pi_norm v j)
                  · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun i => hb i j)
                  · exact norm_nonneg _
                  · exact norm_nonneg _
                _ = (m * B) * ‖v‖ := by simp; ring
            have hfval : ∀ a, ‖f a‖ ≤ h * F0 := by
              intro a
              exact hmat (f a) F0 hF0.le (hf.value a)
            have hfderiv : ∀ a, ‖fderiv ℝ f a‖ ≤ d * (h * F1) := by
              intro a
              apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
              intro v
              have hv : v = ∑ l : Fin d, v l • basisVec l := by
                ext l
                simp [basisVec, Finset.sum_apply, Pi.single_apply]
              calc
                ‖(fderiv ℝ f a) v‖ = ‖∑ l : Fin d, v l • (fderiv ℝ f a) (basisVec l)‖ := by
                  conv_lhs => rw [hv]
                  simp
                _ ≤ ∑ l : Fin d, ‖v l • (fderiv ℝ f a) (basisVec l)‖ := norm_sum_le _ _
                _ ≤ ∑ l : Fin d, ‖v‖ * (h * F1) := by
                  apply Finset.sum_le_sum
                  intro l _
                  rw [norm_smul]
                  apply mul_le_mul (norm_le_pi_norm v l)
                  · exact hmat ((fderiv ℝ f a) (basisVec l)) F1 hF1.le
                      (fun i j => hf.deriv a i j l)
                  · exact norm_nonneg _
                  · exact norm_nonneg _
                _ = (d * (h * F1)) * ‖v‖ := by simp; ring
            have hflip : ∀ a b, ‖f a - f b‖ ≤ d * h * F1 * ‖a - b‖ := by
              intro a b
              have H := (convex_univ : Convex ℝ (Set.univ : Set (Vec d))).norm_image_sub_le_of_norm_fderiv_le
                (fun z _ => (hf.smooth.differentiable (by norm_num)).differentiableAt)
                (fun z _ => hfderiv z) (Set.mem_univ b) (Set.mem_univ a)
              simpa [mul_assoc] using H
            let R : {X : Type} → (X → X → Vec d) → (ℕ → X) → ℕ → Vec d :=
              fun {X} A u n => ∑ i ∈ Finset.range n, A (u i) (u (i + 1))
            have hRsplit : ∀ {X : Type} (A : X → X → Vec d) (u : ℕ → X) (k n : ℕ),
                R A u (k + n + 2) = R A u k + A (u k) (u (k + 1)) +
                  A (u (k + 1)) (u (k + 2)) + R A (fun i => u (i + k + 2)) n := by
              intro X A u k n
              dsimp [R]
              rw [show k + n + 2 = (k + 2) + n by omega, Finset.sum_range_add]
              simp only [Finset.sum_range_succ]
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            have hRsplit1 : ∀ {X : Type} (A : X → X → Vec d) (u : ℕ → X) (k n : ℕ),
                R A u (k + n + 1) = R A u k + A (u k) (u (k + 1)) +
                  R A (fun i => u (i + k + 1)) n := by
              intro X A u k n
              dsimp [R]
              rw [show k + n + 1 = (k + 1) + n by omega, Finset.sum_range_add]
              simp only [Finset.sum_range_succ]
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            have hRdelete : ∀ {X : Type} (A : X → X → Vec d) (u : ℕ → X) (k n : ℕ),
                let v := fun i => if i ≤ k then u i else u (i + 1)
                R A u (k + n + 2) - R A v (k + n + 1) =
                  A (u k) (u (k + 1)) + A (u (k + 1)) (u (k + 2)) - A (u k) (u (k + 2)) := by
              intro X A u k n v
              rw [hRsplit, hRsplit1]
              have hpre : R A v k = R A u k := by
                apply Finset.sum_congr rfl
                intro i hi
                have hi' := Finset.mem_range.mp hi
                dsimp [v]
                simp [show i ≤ k by omega, show i + 1 ≤ k by omega]
              have htail : (fun i => v (i + k + 1)) = (fun i => u (i + k + 2)) := by
                funext i
                dsimp [v]
                simp [show ¬ i + k + 1 ≤ k by omega, show i + k + 1 + 1 = i + k + 2 by omega]
              rw [hpre, htail]
              dsimp [v]
              simp only [le_refl, ↓reduceIte, show ¬ k + 1 ≤ k by omega]
              abel
            have hsmall : ∀ (u : ℕ → ℝ) (n : ℕ), Monotone u → 0 < n →
                ∃ k < n, u (k + 2) - u k ≤ 2 * (u (n + 1) - u 0) / n := by
              intro u n hu hn
              have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
              have hsum : (∑ k ∈ Finset.range n, (u (k + 2) - u k)) =
                  (u (n + 1) - u 1) + (u n - u 0) := by
                calc
                  _ = (∑ k ∈ Finset.range n, ((u (k + 2) - u (k + 1)) +
                      (u (k + 1) - u k))) := by congr 1; funext k; ring
                  _ = _ := by
                    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun k => u (k + 1)),
                      Finset.sum_range_sub u]
              have hsumle : (∑ k ∈ Finset.range n, (u (k + 2) - u k)) ≤
                  ∑ k ∈ Finset.range n, 2 * (u (n + 1) - u 0) / n := by
                rw [hsum]
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                rw [mul_div_cancel₀ _ hnR]
                linarith [hu (show n ≤ n + 1 by omega), hu (show 0 ≤ 1 by omega)]
              obtain ⟨k, hk, h⟩ := Finset.exists_le_of_sum_le
                (show (Finset.range n).Nonempty from ⟨0, Finset.mem_range.mpr hn⟩) hsumle
              exact ⟨k, Finset.mem_range.mp hk, h⟩
            have hprod : ∀ u v L z : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ L → 0 < z →
                u + v ≤ 2 * L / z →
                u ^ alpha * v ^ alpha ≤ L ^ (2 * alpha) * z ^ (-2 * alpha) := by
              intro u v L z hu hv hL hz hsum
              have hLz : 0 ≤ L / z := div_nonneg hL hz.le
              have huv : u * v ≤ (L / z) ^ 2 := by
                have hsum' : u + v ≤ 2 * (L / z) := by simpa [mul_div_assoc] using hsum
                nlinarith [sq_nonneg (u - v), mul_nonneg hu hv]
              calc
                _ = (u * v) ^ alpha := (Real.mul_rpow hu hv).symm
                _ ≤ ((L / z) ^ 2) ^ alpha := Real.rpow_le_rpow (mul_nonneg hu hv) huv ha0.le
                _ = (L / z) ^ (2 * alpha) := by rw [← Real.rpow_natCast_mul hLz]; norm_num
                _ = L ^ (2 * alpha) * z ^ (-2 * alpha) := by
                  rw [Real.div_rpow hL hz.le, show -2 * alpha = -(2 * alpha) by ring, Real.rpow_neg hz.le]
                  ring
            have hfinite : ∀ {X : Type} [Preorder X] (T : X → ℝ), Monotone T →
                ∀ (A : X → X → Vec d) (a b : X) (M : ℝ), 0 ≤ M →
                (∀ s u t : X, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
                  ‖A s u + A u t - A s t‖ ≤ M * (T u - T s) ^ alpha * (T t - T u) ^ alpha) →
                ∀ (n : ℕ) (u : ℕ → X), Monotone u → a ≤ u 0 → u (n + 1) ≤ b →
                  ‖R A u (n + 1) - A (u 0) (u (n + 1))‖ ≤
                    M * (T (u (n + 1)) - T (u 0)) ^ (2 * alpha) *
                      ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (-2 * alpha) := by
              intro X _ T hT A a b M hM hA n
              induction n with
              | zero =>
                intro u hu hau hub
                simp [R]
              | succ n ih =>
                intro u hu hau hub
                obtain ⟨k, hk, hgap⟩ := hsmall (T ∘ u) (n + 1) (hT.comp hu) (by omega)
                let v : ℕ → X := fun i => if i ≤ k then u i else u (i + 1)
                have hv : Monotone v := by
                  intro i j hij
                  dsimp [v]
                  split_ifs <;> apply hu <;> omega
                have hv0 : v 0 = u 0 := by simp [v]
                have hvlast : v (n + 1) = u (n + 2) := by simp [v, show ¬ n + 1 ≤ k by omega]
                have hdel : R A u (n + 2) - R A v (n + 1) =
                    A (u k) (u (k + 1)) + A (u (k + 1)) (u (k + 2)) - A (u k) (u (k + 2)) := by
                  have H := hRdelete A u k (n - k)
                  simpa only [show k + (n - k) + 2 = n + 2 by omega,
                    show k + (n - k) + 1 = n + 1 by omega] using H
                have hinc : ‖R A u (n + 2) - R A v (n + 1)‖ ≤
                    M * (T (u (n + 2)) - T (u 0)) ^ (2 * alpha) *
                      ((n + 1 : ℕ) : ℝ) ^ (-2 * alpha) := by
                  rw [hdel]
                  calc
                    _ ≤ M * (T (u (k + 1)) - T (u k)) ^ alpha * (T (u (k + 2)) - T (u (k + 1))) ^ alpha :=
                      hA _ _ _ (hau.trans (hu (by omega))) (hu (by omega)) (hu (by omega))
                        ((hu (show k + 2 ≤ n + 2 by omega)).trans hub)
                    _ ≤ _ := by
                      have Hp := hprod (T (u (k + 1)) - T (u k)) (T (u (k + 2)) - T (u (k + 1)))
                        (T (u (n + 2)) - T (u 0)) (n + 1)
                        (sub_nonneg.mpr (hT (hu (by omega)))) (sub_nonneg.mpr (hT (hu (by omega))))
                        (sub_nonneg.mpr (hT (hu (by omega)))) (by positivity) (by simpa [Function.comp_def] using hgap)
                      simpa only [mul_assoc, Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_left Hp hM
                have H := ih v hv (by simpa only [hv0] using hau) (by simpa only [hvlast] using hub)
                rw [hv0, hvlast] at H
                have Htri : ‖R A u (n + 2) - A (u 0) (u (n + 2))‖ ≤
                    ‖R A u (n + 2) - R A v (n + 1)‖ + ‖R A v (n + 1) - A (u 0) (u (n + 2))‖ := by
                  calc
                    _ = ‖(R A u (n + 2) - R A v (n + 1)) + (R A v (n + 1) - A (u 0) (u (n + 2)))‖ := by congr 1; abel
                    _ ≤ _ := norm_add_le _ _
                simp only [Finset.sum_range_succ] at ⊢
                nlinarith only [Htri, hinc, H]
            have hsumK : Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-2 * alpha)) := by
              exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
            have hfiniteK : ∀ {X : Type} [Preorder X] (T : X → ℝ), Monotone T →
                ∀ (A : X → X → Vec d) (a b : X) (M : ℝ), 0 ≤ M →
                (∀ s u t : X, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
                  ‖A s u + A u t - A s t‖ ≤ M * (T u - T s) ^ alpha * (T t - T u) ^ alpha) →
                ∀ (n : ℕ) (u : ℕ → X), Monotone u → a ≤ u 0 → u (n + 1) ≤ b →
                  ‖R A u (n + 1) - A (u 0) (u (n + 1))‖ ≤
                    youngK alpha * M * (T (u (n + 1)) - T (u 0)) ^ (2 * alpha) := by
              intro X _ T hT A a b M hM hA n u hu hau hub
              have H := hfinite T hT A a b M hM hA n u hu hau hub
              have Hs : (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (-2 * alpha)) ≤ youngK alpha := by
                have Hs := hsumK.sum_le_tsum (Finset.range n) (fun i _ => Real.rpow_nonneg (by positivity) _)
                unfold youngK
                linarith
              calc
                _ ≤ _ := H
                _ ≤ _ := by nlinarith [mul_nonneg hM (Real.rpow_nonneg (sub_nonneg.mpr (hT (hu (Nat.zero_le (n + 1))))) (2 * alpha))]
            have hxle : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
                ‖x t - x s‖ ≤ C * (t - s) ^ alpha := by
              intro s hs t ht hst
              rcases hst.eq_or_lt with rfl | hst
              · simp [Real.zero_rpow ha0.ne']
              · exact hx s hs t ht hst
            have hdefect : ∀ {X : Type} [Preorder X] (T : X → ℝ) (Y : X → Vec d)
                (a b : X) (M : ℝ), 0 ≤ M → Monotone T →
                (∀ i, a ≤ i → i ≤ b → T i ∈ Set.Icc (0 : ℝ) 1) →
                (∀ i j, a ≤ i → i ≤ j → j ≤ b → ‖Y j - Y i‖ ≤ M * (T j - T i) ^ alpha) →
                ∀ i j k, a ≤ i → i ≤ j → j ≤ k → k ≤ b →
                  ‖f (Y i) (x (T j) - x (T i)) + f (Y j) (x (T k) - x (T j)) -
                    f (Y i) (x (T k) - x (T i))‖ ≤
                      (d * h * F1 * M * C) * (T j - T i) ^ alpha * (T k - T j) ^ alpha := by
              intro X _ T Y a b M hM hT hdom hY i j k hai hij hjk hkb
              have heq : f (Y i) (x (T j) - x (T i)) + f (Y j) (x (T k) - x (T j)) -
                  f (Y i) (x (T k) - x (T i)) = (f (Y j) - f (Y i)) (x (T k) - x (T j)) := by
                simp only [map_sub, sub_apply]
                abel
              rw [heq]
              calc
                _ ≤ ‖f (Y j) - f (Y i)‖ * ‖x (T k) - x (T j)‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ (d * h * F1 * (M * (T j - T i) ^ alpha)) *
                    (C * (T k - T j) ^ alpha) := by
                  apply mul_le_mul
                  · exact (hflip (Y j) (Y i)).trans (by gcongr; exact hY i j hai hij (hjk.trans hkb))
                  · exact hxle _ (hdom j (hai.trans hij) (hjk.trans hkb)) _ (hdom k (hai.trans (hij.trans hjk)) hkb) (hT hjk)
                  · exact norm_nonneg _
                  · have hp := Real.rpow_nonneg (sub_nonneg.mpr (hT hij)) alpha
                    positivity
                _ = _ := by ring
            have hEulerRem : ∀ (T : ℕ → ℝ) (Y : ℕ → Vec d) (n : ℕ), Monotone T →
                (∀ i ≤ n, T i ∈ Set.Icc (0 : ℝ) 1) →
                (∀ i < n, Y (i + 1) - Y i = f (Y i) (x (T (i + 1)) - x (T i))) →
                ∀ (i j : ℕ) (M : ℝ), i ≤ j → j ≤ n → 0 ≤ M →
                (∀ r s, i ≤ r → r ≤ s → s ≤ j → ‖Y s - Y r‖ ≤ M * (T s - T r) ^ alpha) →
                ‖Y j - Y i - f (Y i) (x (T j) - x (T i))‖ ≤
                  youngK alpha * (d * h * F1 * M * C) * (T j - T i) ^ (2 * alpha) := by
              intro T Y n hT hdom hrec i j M hij hjn hM hY
              rcases hij.eq_or_lt with rfl | hij
              · simp [Real.zero_rpow (by linarith : 2 * alpha ≠ 0)]
              let A : ℕ → ℕ → Vec d := fun r s => f (Y r) (x (T s) - x (T r))
              let u : ℕ → ℕ := fun k => min (i + k) j
              have hu : Monotone u := fun r s hrs => min_le_min_right j (Nat.add_le_add_left hrs i)
              have hu0 : u 0 = i := by simp [u, hij.le]
              have hulast : u (j - i - 1 + 1) = j := by dsimp [u]; omega
              have hs : R A u (j - i - 1 + 1) = Y j - Y i := by
                have hn : j - i - 1 + 1 = j - i := by omega
                rw [hn]
                change (∑ k ∈ Finset.range (j - i), A (u k) (u (k + 1))) = _
                calc
                  _ = ∑ k ∈ Finset.range (j - i), (Y (i + k + 1) - Y (i + k)) := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    have hk' := Finset.mem_range.mp hk
                    dsimp [A, u]
                    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
                    simpa only [Nat.add_assoc] using (hrec (i + k) (by omega)).symm
                  _ = Y j - Y i := by
                    simpa only [show i + (j - i) = j by omega, Nat.add_zero, Nat.add_assoc] using
                      Finset.sum_range_sub (fun k => Y (i + k)) (j - i)
              have H := hfiniteK T hT A i j (d * h * F1 * M * C) (by positivity)
                (hdefect T Y i j M hM hT (fun r hir hrj => hdom r (hrj.trans hjn)) hY)
                (j - i - 1) u hu (by rw [hu0]) (by rw [hulast])
              simpa only [hs, hu0, hulast, A] using H
            have hdiscreteLocal : ∀ (T : ℕ → ℝ) (Y : ℕ → Vec d) (n : ℕ) (δ : ℝ),
                StrictMono T → 0 < δ →
                youngK alpha * (d * h * F1 * C) * δ ^ alpha ≤ 1 / 2 →
                (∀ i ≤ n, T i ∈ Set.Icc (0 : ℝ) 1) →
                (∀ i < n, Y (i + 1) - Y i = f (Y i) (x (T (i + 1)) - x (T i))) →
                ∀ i j, i ≤ j → j ≤ n → T j - T i ≤ δ →
                  ‖Y j - Y i‖ ≤ 2 * h * F0 * C * (T j - T i) ^ alpha := by
              intro T Y n δ hT hδ hδsmall hdom hrec
              let P : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ
              let Q : Fin (n + 1) × Fin (n + 1) → ℝ := fun ij =>
                if ij.1 < ij.2 ∧ T ij.2 - T ij.1 ≤ δ then
                  ‖Y ij.2 - Y ij.1‖ / (T ij.2 - T ij.1) ^ alpha else 0
              let M : ℝ := P.sup' (by simp [P]) Q
              have hM0 : 0 ≤ M := by
                have H := Finset.le_sup' Q (show ((0, 0) : Fin (n + 1) × Fin (n + 1)) ∈ P by simp [P])
                simpa only [Q, lt_self_iff_false, false_and, ↓reduceIte] using H
              have hbound : ∀ i j, i ≤ j → j ≤ n → T j - T i ≤ δ →
                  ‖Y j - Y i‖ ≤ M * (T j - T i) ^ alpha := by
                intro i j hij hjn hgap
                rcases hij.eq_or_lt with rfl | hij
                · simp [Real.zero_rpow ha0.ne']
                have hp : 0 < (T j - T i) ^ alpha := Real.rpow_pos_of_pos (sub_pos.mpr (hT hij)) _
                have H := Finset.le_sup' Q (show
                  ((⟨i, by omega⟩, ⟨j, by omega⟩) : Fin (n + 1) × Fin (n + 1)) ∈ P by simp [P])
                have H' : ‖Y j - Y i‖ / (T j - T i) ^ alpha ≤ M := by
                  simpa only [Q, Fin.mk_lt_mk, if_pos (And.intro hij hgap)] using H
                exact (div_le_iff₀ hp).mp H'
              have hM : M ≤ h * F0 * C + M / 2 := by
                apply Finset.sup'_le
                intro ij hij
                dsimp [Q]
                split_ifs with hc
                · let i : ℕ := ij.1
                  let j : ℕ := ij.2
                  have hij' : i < j := hc.1
                  have hjn : j ≤ n := by have := ij.2.isLt; omega
                  have hgap : T j - T i ≤ δ := hc.2
                  have hp : 0 < (T j - T i) ^ alpha := Real.rpow_pos_of_pos (sub_pos.mpr (hT hij')) _
                  have Hr := hEulerRem T Y n hT.monotone hdom hrec i j M hij'.le hjn hM0
                    (fun r s hir hrs hsj => hbound r s hrs (hsj.trans hjn) (by
                      calc T s - T r ≤ T j - T i := sub_le_sub (hT.monotone hsj) (hT.monotone hir)
                           _ ≤ δ := hgap))
                  have HA : ‖f (Y i) (x (T j) - x (T i))‖ ≤ h * F0 * C * (T j - T i) ^ alpha := by
                    calc
                      _ ≤ ‖f (Y i)‖ * ‖x (T j) - x (T i)‖ := ContinuousLinearMap.le_opNorm _ _
                      _ ≤ (h * F0) * (C * (T j - T i) ^ alpha) :=
                        mul_le_mul (hfval _) (hxle _ (hdom i (by omega)) _ (hdom j hjn) (hT hij').le)
                          (norm_nonneg _) (by positivity)
                      _ = _ := by ring
                  have Htri : ‖Y j - Y i‖ ≤ ‖Y j - Y i - f (Y i) (x (T j) - x (T i))‖ +
                      ‖f (Y i) (x (T j) - x (T i))‖ := by
                    simpa only [sub_add_cancel] using norm_add_le
                      (Y j - Y i - f (Y i) (x (T j) - x (T i))) (f (Y i) (x (T j) - x (T i)))
                  have Hc : youngK alpha * (d * h * F1 * C) * (T j - T i) ^ alpha ≤ 1 / 2 := by
                    calc
                      _ ≤ youngK alpha * (d * h * F1 * C) * δ ^ alpha := by
                        gcongr
                        exact sub_nonneg.mpr (hT hij').le
                      _ ≤ _ := hδsmall
                  have Hmul := mul_le_mul_of_nonneg_right Hc (mul_nonneg hM0 hp.le)
                  have Hpow : (T j - T i) ^ (2 * alpha) = (T j - T i) ^ alpha * (T j - T i) ^ alpha := by
                    rw [show 2 * alpha = alpha + alpha by ring, Real.rpow_add (sub_pos.mpr (hT hij'))]
                  rw [Hpow] at Hr
                  apply (div_le_iff₀ hp).mpr
                  nlinarith
                · positivity
              have hM' : M ≤ 2 * h * F0 * C := by linarith
              intro i j hij hjn hgap
              exact (hbound i j hij hjn hgap).trans (mul_le_mul_of_nonneg_right hM'
                (Real.rpow_nonneg (sub_nonneg.mpr (hT.monotone hij)) _))
            have hdyastrict : ∀ n : ℕ, StrictMono (dyadic n) := by
              intro n i j hij
              unfold dyadic
              exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
            have hdyadom : ∀ (n i : ℕ), i ≤ 2 ^ n → dyadic n i ∈ Set.Icc (0 : ℝ) 1 := by
              intro n i hi
              unfold dyadic
              constructor
              · positivity
              · apply (div_le_one (by positivity)).mpr
                exact_mod_cast hi
            have hmesh0 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))) Filter.atTop (nhds 0) := by
              have H := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
              simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow] using H
            have hmexists : ∃ m : ℕ, youngK alpha * (d * h * F1 * C) *
                ((2 : ℝ) ^ (-(m : ℝ))) ^ alpha ≤ 1 / 2 := by
              have H := (hmesh0.rpow_const (Or.inr ha0.le)).const_mul (youngK alpha * (d * h * F1 * C))
              simp only [Real.zero_rpow ha0.ne', mul_zero] at H
              obtain ⟨m, hm⟩ := (H.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
              exact ⟨m, hm.le⟩
            obtain ⟨m, hm⟩ := hmexists
            let δ : ℝ := (2 : ℝ) ^ (-(m : ℝ))
            have hδ : 0 < δ := by dsimp [δ]; positivity
            let B : ℝ := (2 ^ m : ℕ) * (2 * h * F0 * C)
            have hB : 0 < B := by dsimp [B]; positivity
            have hgrid : ∀ n : ℕ, m ≤ n → ∀ i j : ℕ, i ≤ j → j ≤ 2 ^ n →
                ‖eulerValue f x y0 n j - eulerValue f x y0 n i‖ ≤ B * (dyadic n j - dyadic n i) ^ alpha := by
              intro n hmn
              let Y : ℕ → Vec d := eulerValue f x y0 n
              have hrec : ∀ i < 2 ^ n, Y (i + 1) - Y i = f (Y i) (x (dyadic n (i + 1)) - x (dyadic n i)) := by
                intro i hi
                simp [Y, eulerValue]
              have hloc := hdiscreteLocal (dyadic n) Y (2 ^ n) δ (hdyastrict n) hδ hm (hdyadom n) hrec
              intro i j hij hjn
              let r : ℕ := 2 ^ (n - m)
              have hr : (2 ^ m : ℕ) * r = 2 ^ n := by dsimp [r]; rw [← pow_add, Nat.add_sub_of_le hmn]
              let u : ℕ → ℕ := fun k => min (i + k * r) j
              have hu0 : u 0 = i := by simp [u, hij]
              have hulast : u (2 ^ m) = j := by dsimp [u]; rw [hr]; omega
              have hu : Monotone u := by
                intro k l hkl
                exact min_le_min_right j (Nat.add_le_add_left (Nat.mul_le_mul_right r hkl) i)
              have huidx : ∀ k, u k ≤ j := fun k => Nat.min_le_right _ _
              have hulow : ∀ k, i ≤ u k := fun k => le_min (by omega) hij
              have hgap : ∀ k, dyadic n (u (k + 1)) - dyadic n (u k) ≤ δ := by
                intro k
                have Hidx : u (k + 1) ≤ u k + r := by
                  dsimp [u]
                  rw [Nat.add_mul]
                  simp only [one_mul, ← Nat.add_assoc]
                  rw [← min_add_add_right]
                  exact min_le_min_left _ (Nat.le_add_right j r)
                have hrR : (r : ℝ) / (2 : ℝ) ^ n = δ := by
                  have hr' : ((2 : ℝ) ^ m) * (r : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hr
                  dsimp [δ]
                  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
                  apply (div_eq_iff (by positivity)).mpr
                  field_simp
                  nlinarith only [hr']
                rw [← hrR]
                unfold dyadic
                rw [← sub_div]
                apply div_le_div_of_nonneg_right _ (by positivity)
                have HidxR : (u (k + 1) : ℝ) ≤ (u k : ℝ) + r := by exact_mod_cast Hidx
                linarith
              have Hsum : (∑ k ∈ Finset.range (2 ^ m), (Y (u (k + 1)) - Y (u k))) = Y j - Y i := by
                simpa only [Function.comp_def, hu0, hulast] using Finset.sum_range_sub (Y ∘ u) (2 ^ m)
              rw [← Hsum]
              calc
                _ ≤ ∑ k ∈ Finset.range (2 ^ m), ‖Y (u (k + 1)) - Y (u k)‖ := norm_sum_le _ _
                _ ≤ ∑ k ∈ Finset.range (2 ^ m), 2 * h * F0 * C * (dyadic n j - dyadic n i) ^ alpha := by
                  apply Finset.sum_le_sum
                  intro k hk
                  calc
                    _ ≤ 2 * h * F0 * C * (dyadic n (u (k + 1)) - dyadic n (u k)) ^ alpha :=
                      hloc _ _ (hu (by omega)) ((huidx _).trans hjn) (hgap k)
                    _ ≤ _ := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      exact Real.rpow_le_rpow (sub_nonneg.mpr ((hdyastrict n).monotone (hu (by omega))))
                        (sub_le_sub ((hdyastrict n).monotone (huidx _)) ((hdyastrict n).monotone (hulow _))) ha0.le
                _ = _ := by simp [B, nsmul_eq_mul]; ring
            let J : ℕ → ℝ → ℕ := fun n t => min ⌊(2 : ℝ) ^ n * t⌋₊ (2 ^ n)
            let τ : ℕ → ℝ → ℝ := fun n t => dyadic n (J n t)
            have hJle : ∀ n t, J n t ≤ 2 ^ n := fun n t => Nat.min_le_right _ _
            have hJmono : ∀ n, Monotone (J n) := by
              intro n s t hst
              exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity)))
            have hτdom : ∀ n t, τ n t ∈ Set.Icc (0 : ℝ) 1 := fun n t => hdyadom n _ (hJle n t)
            have hτerr : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
                t - (2 : ℝ) ^ (-(n : ℝ)) ≤ τ n t ∧ τ n t ≤ t := by
              intro n t ht
              have hp : 0 < (2 : ℝ) ^ n := by positivity
              have hfloor : ⌊(2 : ℝ) ^ n * t⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by
                simpa only [Nat.cast_pow, Nat.cast_ofNat] using mul_le_of_le_one_right hp.le ht.2)
              have hJ : J n t = ⌊(2 : ℝ) ^ n * t⌋₊ := Nat.min_eq_left hfloor
              dsimp [τ]
              unfold dyadic
              rw [hJ, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
              have Hlo := Nat.floor_le (mul_nonneg hp.le ht.1)
              have Hhi := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
              constructor
              · apply (le_div_iff₀ hp).mpr
                have Hinv : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ hp.ne'
                rw [sub_mul, Hinv]
                linarith only [Hhi]
              · exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using Hlo)
            have hτlim : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                Filter.Tendsto (fun n : ℕ => τ (n + m) t) Filter.atTop (nhds t) := by
              intro t ht
              have Hmesh : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((n + m : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
                hmesh0.comp (Filter.tendsto_add_atTop_nat m)
              have Hleft : Filter.Tendsto (fun n : ℕ => t - (2 : ℝ) ^ (-((n + m : ℕ) : ℝ))) Filter.atTop (nhds t) := by
                simpa only [sub_zero] using tendsto_const_nhds.sub Hmesh
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le Hleft tendsto_const_nhds
                (fun n => (hτerr (n + m) t ht).1) (fun n => (hτerr (n + m) t ht).2)
            let Z : ℕ → ℝ → Vec d := fun n t => eulerValue f x y0 (n + m) (J (n + m) t)
            have hZ0 : ∀ n, Z n 0 = y0 := by intro n; simp [Z, J, eulerValue]
            have hZbound : ∀ n t, ‖Z n t - y0‖ ≤ B := by
              intro n t
              have H := hgrid (n + m) (by omega) 0 (J (n + m) t) (by omega) (hJle _ _)
              have Hτ := hτdom (n + m) t
              simp only [eulerValue, dyadic, Nat.cast_zero, zero_div, sub_zero] at H
              change ‖Z n t - y0‖ ≤ B
              refine H.trans ?_
              have Hp : (τ (n + m) t) ^ alpha ≤ 1 := by
                simpa only [Real.one_rpow] using Real.rpow_le_rpow Hτ.1 Hτ.2 ha0.le
              simpa only [mul_one, τ, dyadic] using mul_le_mul_of_nonneg_left Hp hB.le
            have hcompact : IsCompact {z : ℝ → Vec d | ∀ t, z t ∈ Metric.closedBall y0 B} :=
              isCompact_pi_infinite (fun _ => isCompact_closedBall y0 B)
            obtain ⟨y, hyball, hycluster⟩ := hcompact.exists_mapClusterPt
              (f := Filter.atTop) (u := Z) (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall (by
                intro n t
                simpa only [Metric.mem_closedBall, dist_eq_norm] using hZbound n t)))
            obtain ⟨U, hU, hyU⟩ := mapClusterPt_iff_ultrafilter.mp hycluster
            have hyconv : ∀ t, Filter.Tendsto (fun n => Z n t) U (nhds (y t)) :=
              tendsto_pi_nhds.mp hyU
            have hyinit : y 0 = y0 := by
              have H : Filter.Tendsto (fun _ : ℕ => y0) U (nhds (y 0)) := by
                simpa only [hZ0] using hyconv 0
              exact tendsto_nhds_unique H tendsto_const_nhds
            have hyHolder : HolderBound alpha B y := by
              intro s hs t ht hst
              have Hineq : ∀ n, ‖Z n t - Z n s‖ ≤ B * (τ (n + m) t - τ (n + m) s) ^ alpha := by
                intro n
                exact hgrid (n + m) (by omega) _ _ (hJmono (n + m) hst.le) (hJle _ _)
              have HL := ((hyconv t).sub (hyconv s)).norm
              have HR := (((hτlim t ht).mono_left hU).sub ((hτlim s hs).mono_left hU)).rpow_const (Or.inr ha0.le)
              exact le_of_tendsto_of_tendsto HL (HR.const_mul B) (Filter.Eventually.of_forall Hineq)
            have hxτconv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                Filter.Tendsto (fun n => x (τ (n + m) t)) U (nhds (x t)) := by
              intro t ht
              exact (hxcont t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
                ⟨(hτlim t ht).mono_left hU, Filter.Eventually.of_forall (fun n => hτdom (n + m) t)⟩)
            let D : ℝ := youngK alpha * (d * h * F1 * B * C)
            have hD : 0 < D := by dsimp [D]; positivity
            have hyrem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
                ‖y t - y s - f (y s) (x t - x s)‖ ≤ D * (t - s) ^ (2 * alpha) := by
              intro s hs t ht hst
              have Hineq : ∀ n, ‖Z n t - Z n s - f (Z n s) (x (τ (n + m) t) - x (τ (n + m) s))‖ ≤
                  D * (τ (n + m) t - τ (n + m) s) ^ (2 * alpha) := by
                intro n
                apply hEulerRem (dyadic (n + m)) (eulerValue f x y0 (n + m)) (2 ^ (n + m))
                  (hdyastrict _).monotone (hdyadom _) (fun i _ => by simp [eulerValue])
                  _ _ B (hJmono _ hst) (hJle _ _) hB.le
                intro i j hi hij hj
                exact hgrid (n + m) (by omega) i j hij (hj.trans (hJle _ _))
              have Hf := hf.smooth.continuous.tendsto (y s) |>.comp (hyconv s)
              have Hx := (hxτconv t ht).sub (hxτconv s hs)
              have Happ : Filter.Tendsto (fun n => f (Z n s) (x (τ (n + m) t) - x (τ (n + m) s))) U
                  (nhds (f (y s) (x t - x s))) := by
                exact ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (Hf.prodMk_nhds Hx)
              have HL := (((hyconv t).sub (hyconv s)).sub Happ).norm
              have HR := ((((hτlim t ht).mono_left hU).sub ((hτlim s hs).mono_left hU)).rpow_const
                (Or.inr (by linarith : 0 ≤ 2 * alpha))).const_mul D
              exact le_of_tendsto_of_tendsto HL HR (Filter.Eventually.of_forall Hineq)
            have htel : ∀ {E : Type} [AddCommGroup E] (n : ℕ) (g : Fin (n + 1) → E),
                (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
              intro E _ n
              induction n with
              | zero => intro g; simp
              | succ n ih =>
                intro g
                rw [Fin.sum_univ_succ]
                have H := ih (fun i => g i.succ)
                change (g 1 - g 0) + (∑ i : Fin n, (g i.succ.succ - g i.castSucc.succ)) = _
                rw [H]
                simp only [Fin.succ_last, Fin.succ_zero_eq_one]
                abel
            have hptdom : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
                ∀ (p : HairerLiFBM.SemiDet.Partition 0 t) i, p.pt i ∈ Set.Icc (0 : ℝ) 1 := by
              intro t ht p i
              constructor
              · calc 0 = p.pt 0 := p.first.symm
                     _ ≤ p.pt i := p.mono (Fin.zero_le i)
              · calc p.pt i ≤ p.pt (Fin.last p.n) := p.mono (Fin.le_last i)
                     _ = t := p.last
                     _ ≤ 1 := ht.2
            have hptstep : ∀ {t : ℝ} (p : HairerLiFBM.SemiDet.Partition 0 t) (i : Fin p.n),
                0 ≤ p.pt i.succ - p.pt i.castSucc := by
              intro t p i
              exact sub_nonneg.mpr (p.mono (Fin.castSucc_le_succ i))
            have hptsum : ∀ {t : ℝ} (p : HairerLiFBM.SemiDet.Partition 0 t),
                (∑ i : Fin p.n, (p.pt i.succ - p.pt i.castSucc)) = t := by
              intro t p
              simpa only [p.first, p.last, sub_zero] using htel p.n p.pt
            have hypowvar : FiniteVariation (1 / alpha) y := by
              refine ⟨B ^ (1 / alpha), ?_⟩
              intro p
              have H : ∀ i : Fin p.n,
                  ‖y (p.pt i.succ) - y (p.pt i.castSucc)‖ ^ (1 / alpha) ≤
                    B ^ (1 / alpha) * (p.pt i.succ - p.pt i.castSucc) := by
                intro i
                have hstep := hptstep p i
                have Hinc : ‖y (p.pt i.succ) - y (p.pt i.castSucc)‖ ≤ B * (p.pt i.succ - p.pt i.castSucc) ^ alpha := by
                  rcases (p.mono (Fin.castSucc_le_succ i)).eq_or_lt with heq | hlt
                  · simp [heq, Real.zero_rpow ha0.ne']
                  · exact hyHolder _ (hptdom (by simp) p _) _ (hptdom (by simp) p _) hlt
                calc
                  _ ≤ (B * (p.pt i.succ - p.pt i.castSucc) ^ alpha) ^ (1 / alpha) :=
                    Real.rpow_le_rpow (norm_nonneg _) Hinc (by positivity)
                  _ = _ := by
                    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hstep _), ← Real.rpow_mul hstep]
                    simp [ha0.ne']
              calc
                _ ≤ ∑ i : Fin p.n, B ^ (1 / alpha) * (p.pt i.succ - p.pt i.castSucc) := Finset.sum_le_sum (fun i _ => H i)
                _ = _ := by rw [← Finset.mul_sum, hptsum]; simp
            have hycont : ContinuousOn y (Set.Icc (0 : ℝ) 1) := by
              have HH : HolderOnWith (NNReal.mk B hB.le) (NNReal.mk alpha ha0.le) y (Set.Icc (0 : ℝ) 1) := by
                intro s hs t ht
                rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq]
                simp only [dist_eq_norm, Real.norm_eq_abs]
                change ENNReal.ofReal ‖y s - y t‖ ≤ ENNReal.ofReal B * ENNReal.ofReal |s - t| ^ alpha
                rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ha0.le, ← ENNReal.ofReal_mul hB.le]
                apply ENNReal.ofReal_le_ofReal
                rcases lt_trichotomy s t with hst | rfl | hts
                · simpa [norm_sub_rev, abs_of_neg (sub_neg.mpr hst)] using hyHolder s hs t ht hst
                · simp [Real.zero_rpow ha0.ne']
                · simpa [abs_of_pos (sub_pos.mpr hts)] using hyHolder t ht s hs hts
              exact HH.continuousOn ha0
            have hmeshle : ∀ {t : ℝ} (p : HairerLiFBM.SemiDet.Partition 0 t) (i : Fin p.n),
                p.pt i.succ - p.pt i.castSucc ≤ p.mesh := by
              intro t p i
              unfold HairerLiFBM.SemiDet.Partition.mesh
              exact le_ciSup (Set.finite_range (fun i : Fin p.n => p.pt i.succ - p.pt i.castSucc)).bddAbove i
            have hmeshnonneg : ∀ {t : ℝ} (p : HairerLiFBM.SemiDet.Partition 0 t), 0 ≤ p.mesh := by
              intro t p
              rcases eq_zero_or_pos p.n with h | h
              · have hempty : IsEmpty (Fin p.n) := by rw [h]; infer_instance
                letI := hempty
                simp [HairerLiFBM.SemiDet.Partition.mesh]
              · exact (hptstep p ⟨0, h⟩).trans (hmeshle p ⟨0, h⟩)
            have hyint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                HairerLiFBM.SemiDet.IsYoungIntegral (fun r => f (y r)) x 0 t (y t - y0) := by
              intro t ht ε hε
              have hβ : 0 < 2 * alpha - 1 := by linarith
              have Hlim : Filter.Tendsto (fun r : ℝ => D * r ^ (2 * alpha - 1)) (nhds 0) (nhds 0) := by
                simpa [Real.zero_rpow hβ.ne'] using
                  ((Real.continuous_rpow_const hβ.le).tendsto 0).const_mul D
              obtain ⟨δ, hδ, Hδ⟩ := Metric.tendsto_nhds_nhds.mp Hlim ε hε
              refine ⟨δ, hδ, ?_⟩
              intro p hp
              have Hδ' : D * p.mesh ^ (2 * alpha - 1) < ε := by
                have H := Hδ (show dist p.mesh 0 < δ by simpa [Real.dist_eq, abs_of_nonneg (hmeshnonneg p)] using hp)
                exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using H)
              have Htel : (∑ i : Fin p.n, (y (p.pt i.succ) - y (p.pt i.castSucc))) = y t - y0 := by
                simpa only [Function.comp_def, p.first, p.last, hyinit] using htel p.n (y ∘ p.pt)
              have Heq : (∑ i : Fin p.n, f (y (p.pt i.castSucc)) (x (p.pt i.succ) - x (p.pt i.castSucc))) - (y t - y0) =
                  ∑ i : Fin p.n, (f (y (p.pt i.castSucc)) (x (p.pt i.succ) - x (p.pt i.castSucc)) -
                    (y (p.pt i.succ) - y (p.pt i.castSucc))) := by rw [Finset.sum_sub_distrib, Htel]
              rw [Heq]
              calc
                _ ≤ ∑ i : Fin p.n, ‖f (y (p.pt i.castSucc)) (x (p.pt i.succ) - x (p.pt i.castSucc)) -
                    (y (p.pt i.succ) - y (p.pt i.castSucc))‖ := norm_sum_le _ _
                _ ≤ ∑ i : Fin p.n, D * p.mesh ^ (2 * alpha - 1) * (p.pt i.succ - p.pt i.castSucc) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [norm_sub_rev]
                  calc
                    _ ≤ D * (p.pt i.succ - p.pt i.castSucc) ^ (2 * alpha) :=
                      hyrem _ (hptdom ht p _) _ (hptdom ht p _) (p.mono (Fin.castSucc_le_succ i))
                    _ ≤ _ := by
                      rcases (hptstep p i).eq_or_lt with heq | hpos
                      · simp [← heq, Real.zero_rpow (by linarith : 2 * alpha ≠ 0)]
                      · conv_lhs => rw [show 2 * alpha = (2 * alpha - 1) + 1 by ring,
                          Real.rpow_add hpos, Real.rpow_one]
                        have Hpow := Real.rpow_le_rpow hpos.le (hmeshle p i) hβ.le
                        nlinarith only [mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right Hpow hpos.le) hD.le]
                _ = D * p.mesh ^ (2 * alpha - 1) * t := by rw [← Finset.mul_sum, hptsum]
                _ ≤ D * p.mesh ^ (2 * alpha - 1) := by
                  exact mul_le_of_le_one_right (mul_nonneg hD.le (Real.rpow_nonneg (hmeshnonneg p) _)) ht.2
                _ < ε := Hδ'
            have hexists : ∃ y : ℝ → Vec d, YoungSolution alpha f x y0 y := by
              refine ⟨y, hyinit, hycont, ?_, hyint⟩
              refine ⟨1 / alpha, by positivity, ?_, hypowvar⟩
              have H : 1 / (1 / alpha) = alpha := by field_simp
              rw [H]
              linarith
            have hroughFinite : ∀ (θ : ℝ), 0 ≤ θ →
                ∀ {X : Type} [Preorder X] (T : X → ℝ), Monotone T →
                ∀ (A : X → X → Vec d) (a b : X) (M : ℝ), 0 ≤ M →
                (∀ s u t : X, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
                  ‖A s u + A u t - A s t‖ ≤ M * (T t - T s) ^ θ) →
                ∀ (n : ℕ) (u : ℕ → X), Monotone u → a ≤ u 0 → u (n + 1) ≤ b →
                  ‖R A u (n + 1) - A (u 0) (u (n + 1))‖ ≤
                    M * (2 : ℝ) ^ θ * (T (u (n + 1)) - T (u 0)) ^ θ *
                      ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (-θ) := by
              intro θ hθ X _ T hT A a b M hM hA n
              induction n with
              | zero => intro u hu hau hub; simp [R]
              | succ n ih =>
                intro u hu hau hub
                obtain ⟨k, hk, hgap⟩ := hsmall (T ∘ u) (n + 1) (hT.comp hu) (by omega)
                let v : ℕ → X := fun i => if i ≤ k then u i else u (i + 1)
                have hv : Monotone v := by
                  intro i j hij
                  dsimp [v]
                  split_ifs <;> apply hu <;> omega
                have hv0 : v 0 = u 0 := by simp [v]
                have hvlast : v (n + 1) = u (n + 2) := by simp [v, show ¬ n + 1 ≤ k by omega]
                have hdel : R A u (n + 2) - R A v (n + 1) =
                    A (u k) (u (k + 1)) + A (u (k + 1)) (u (k + 2)) - A (u k) (u (k + 2)) := by
                  have H := hRdelete A u k (n - k)
                  simpa only [show k + (n - k) + 2 = n + 2 by omega,
                    show k + (n - k) + 1 = n + 1 by omega] using H
                have hinc : ‖R A u (n + 2) - R A v (n + 1)‖ ≤
                    M * (2 : ℝ) ^ θ * (T (u (n + 2)) - T (u 0)) ^ θ *
                      ((n + 1 : ℕ) : ℝ) ^ (-θ) := by
                  rw [hdel]
                  calc
                    _ ≤ M * (T (u (k + 2)) - T (u k)) ^ θ :=
                      hA _ _ _ (hau.trans (hu (by omega))) (hu (by omega)) (hu (by omega))
                        ((hu (show k + 2 ≤ n + 2 by omega)).trans hub)
                    _ ≤ M * (2 * (T (u (n + 2)) - T (u 0)) / (n + 1 : ℕ)) ^ θ := by
                      apply mul_le_mul_of_nonneg_left _ hM
                      exact Real.rpow_le_rpow (sub_nonneg.mpr (hT (hu (by omega)))) hgap hθ
                    _ = _ := by
                      rw [Real.div_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (hT (hu (Nat.zero_le (n + 2)))))) (by positivity),
                        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (hT (hu (Nat.zero_le (n + 2))))),
                        Real.rpow_neg (by positivity)]
                      ring
                have H := ih v hv (by simpa only [hv0] using hau) (by simpa only [hvlast] using hub)
                rw [hv0, hvlast] at H
                have Htri : ‖R A u (n + 2) - A (u 0) (u (n + 2))‖ ≤
                    ‖R A u (n + 2) - R A v (n + 1)‖ + ‖R A v (n + 1) - A (u 0) (u (n + 2))‖ := by
                  calc
                    _ = ‖(R A u (n + 2) - R A v (n + 1)) + (R A v (n + 1) - A (u 0) (u (n + 2)))‖ := by congr 1; abel
                    _ ≤ _ := norm_add_le _ _
                simp only [Finset.sum_range_succ] at ⊢
                nlinarith only [Htri, hinc, H]
            have hroughK : ∀ (θ : ℝ), 1 < θ →
                ∀ {X : Type} [Preorder X] (T : X → ℝ), Monotone T →
                ∀ (A : X → X → Vec d) (a b : X) (M : ℝ), 0 ≤ M →
                (∀ s u t : X, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
                  ‖A s u + A u t - A s t‖ ≤ M * (T t - T s) ^ θ) →
                ∀ (n : ℕ) (u : ℕ → X), Monotone u → a ≤ u 0 → u (n + 1) ≤ b →
                  ‖R A u (n + 1) - A (u 0) (u (n + 1))‖ ≤
                    ((2 : ℝ) ^ θ * youngK (θ / 2)) * M * (T (u (n + 1)) - T (u 0)) ^ θ := by
              intro θ hθ X _ T hT A a b M hM hA n u hu hau hub
              have H := hroughFinite θ (by linarith) T hT A a b M hM hA n u hu hau hub
              have Hs : Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-θ)) :=
                (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
              have Hsum : (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (-θ)) ≤ youngK (θ / 2) := by
                have Hs' := Hs.sum_le_tsum (Finset.range n) (fun i _ => Real.rpow_nonneg (by positivity) _)
                unfold youngK
                have he : -2 * (θ / 2) = -θ := by ring
                rw [he]
                linarith only [Hs']
              have hp : 0 ≤ (T (u (n + 1)) - T (u 0)) ^ θ :=
                Real.rpow_nonneg (sub_nonneg.mpr (hT (hu (Nat.zero_le _)))) _
              nlinarith only [H, mul_le_mul_of_nonneg_left Hsum
                (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) θ)) hp)]
            have hvarappend : ∀ (z : ℝ → Vec d) (q : ℝ) {s t : ℝ}, s ≤ t →
                ∀ p : HairerLiFBM.SemiDet.Partition 0 s,
                ∃ p' : HairerLiFBM.SemiDet.Partition 0 t,
                  (∑ i : Fin p'.n, ‖z (p'.pt i.succ) - z (p'.pt i.castSucc)‖ ^ q) =
                    (∑ i : Fin p.n, ‖z (p.pt i.succ) - z (p.pt i.castSucc)‖ ^ q) + ‖z t - z s‖ ^ q := by
              intro z q s t hst p
              let pt : Fin (p.n + 1 + 1) → ℝ := Fin.snoc p.pt t
              have hmono : Monotone pt := by
                apply Fin.monotone_iff_le_succ.mpr
                intro i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simpa only [pt, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, p.last] using hst
                · simpa only [pt, ← Fin.castSucc_succ, Fin.snoc_castSucc] using p.mono (Fin.castSucc_le_succ j)
              have hfirst : pt 0 = 0 := by
                change Fin.snoc (α := fun _ => ℝ) p.pt t (Fin.castSucc (0 : Fin (p.n + 1))) = 0
                rw [Fin.snoc_castSucc, p.first]
              let p' : HairerLiFBM.SemiDet.Partition 0 t :=
                ⟨p.n + 1, pt, hmono, hfirst, Fin.snoc_last _ _⟩
              refine ⟨p', ?_⟩
              change (∑ i : Fin (p.n + 1), ‖z (pt i.succ) - z (pt i.castSucc)‖ ^ q) = _
              rw [Fin.sum_univ_castSucc]
              simp only [pt, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, p.last]
            have hvarcontrol : ∀ (z : ℝ → Vec d) (q : ℝ), 0 < q → FiniteVariation q z →
                ∃ (V : ℝ → ℝ) (W : ℝ), 0 < W ∧
                  (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V t ∧ V t ≤ W) ∧
                  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
                    ‖z t - z s‖ ^ q ≤ V t - V s) := by
              intro z q hq hvar
              obtain ⟨C0, hC0⟩ := hvar
              let E : ℝ → Set ℝ := fun t => {r | ∃ p : HairerLiFBM.SemiDet.Partition 0 t,
                r = ∑ i : Fin p.n, ‖z (p.pt i.succ) - z (p.pt i.castSucc)‖ ^ q}
              have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (E t).Nonempty := by
                intro t ht
                let p0 : HairerLiFBM.SemiDet.Partition 0 0 := ⟨0, fun _ => 0, fun _ _ _ => le_rfl, rfl, rfl⟩
                obtain ⟨p, hp⟩ := hvarappend z q ht.1 p0
                exact ⟨_, p, rfl⟩
              have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove (E t) := by
                intro t ht
                refine ⟨C0, ?_⟩
                rintro r ⟨p, rfl⟩
                obtain ⟨p', hp'⟩ := hvarappend z q ht.2 p
                have H := hC0 p'
                rw [hp'] at H
                have Hnonneg : 0 ≤ ‖z 1 - z t‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
                linarith only [H, Hnonneg]
              let V : ℝ → ℝ := fun t => sSup (E t)
              let W : ℝ := |C0| + 1
              have hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V t ∧ V t ≤ W := by
                intro t ht
                constructor
                · obtain ⟨r, p, rfl⟩ := hne t ht
                  exact (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)).trans
                    (le_csSup (hbd t ht) ⟨p, rfl⟩)
                · have H : V t ≤ C0 := by
                    apply csSup_le (hne t ht)
                    rintro r ⟨p, rfl⟩
                    obtain ⟨p', hp'⟩ := hvarappend z q ht.2 p
                    have H := hC0 p'
                    rw [hp'] at H
                    have Hnonneg : 0 ≤ ‖z 1 - z t‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
                    linarith only [H, Hnonneg]
                  exact H.trans (by dsimp [W]; linarith only [le_abs_self C0])
              refine ⟨V, W, by dsimp [W]; positivity, hV, ?_⟩
              intro s hs t ht hst
              have H : V s ≤ V t - ‖z t - z s‖ ^ q := by
                apply csSup_le (hne s hs)
                rintro r ⟨p, rfl⟩
                obtain ⟨p', hp'⟩ := hvarappend z q hst p
                have H := le_csSup (hbd t ht) (show
                  (∑ i : Fin p'.n, ‖z (p'.pt i.succ) - z (p'.pt i.castSucc)‖ ^ q) ∈ E t from ⟨p', rfl⟩)
                rw [hp'] at H
                linarith only [H]
              linarith only [H]
            have hpartitionLimit : ∀ (z : ℝ → Vec d), YoungSolution alpha f x y0 z →
                ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℕ → HairerLiFBM.SemiDet.Partition 0 t,
                Filter.Tendsto (fun n => (P n).mesh) Filter.atTop (nhds 0) →
                Filter.Tendsto (fun n => ∑ i : Fin (P n).n,
                  f (z ((P n).pt i.castSucc)) (x ((P n).pt i.succ) - x ((P n).pt i.castSucc)))
                  Filter.atTop (nhds (z t - y0)) := by
              intro z hz t ht P hmesh
              apply Metric.tendsto_nhds.mpr
              intro ε hε
              obtain ⟨δ, hδ, Hδ⟩ := hz.2.2.2 t ht ε hε
              filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn
              exact Hδ (P n) hn
            have hintervalLimit : ∀ (z : ℝ → Vec d), YoungSolution alpha f x y0 z →
                ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
                Filter.Tendsto (fun n : ℕ => R (fun a b => f (z a) (x b - x a))
                  (fun k => s + (t - s) * k / (n + 1 : ℕ)) (n + 1))
                  Filter.atTop (nhds (z t - z s)) := by
              intro z hz s hs t ht hst
              let u : ℕ → ℕ → ℝ := fun n k => s * k / (n + 1 : ℕ)
              let v : ℕ → ℕ → ℝ := fun n k =>
                s * min k (n + 1) / (n + 1 : ℕ) + (t - s) * (k - (n + 1) : ℕ) / (n + 1 : ℕ)
              have hu : ∀ n, Monotone (u n) := by
                intro n i j hij
                dsimp [u]
                gcongr
                exact hs.1
              have hv : ∀ n, Monotone (v n) := by
                intro n i j hij
                dsimp [v]
                apply add_le_add
                · apply div_le_div_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_min_right (n + 1) hij) hs.1
                · apply div_le_div_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right hij (n + 1)) (sub_nonneg.mpr hst)
              have hvfirst : ∀ n k, k ≤ n + 1 → v n k = u n k := by
                intro n k hk
                dsimp [v, u]
                rw [Nat.min_eq_left hk, Nat.sub_eq_zero_of_le hk]
                simp
              have hvsecond : ∀ n k, v n (n + 1 + k) = s + (t - s) * k / (n + 1 : ℕ) := by
                intro n k
                dsimp [v]
                rw [Nat.min_eq_right (by omega), Nat.add_sub_cancel_left]
                have hp : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                rw [mul_div_cancel_right₀ s hp]
              have huend : ∀ n, u n (n + 1) = s := by intro n; dsimp [u]; field_simp
              have hvend : ∀ n, v n (2 * (n + 1)) = t := by
                intro n
                rw [show 2 * (n + 1) = n + 1 + (n + 1) by omega, hvsecond]
                field_simp
                ring
              let P : ℕ → HairerLiFBM.SemiDet.Partition 0 s := fun n =>
                ⟨n + 1, fun i => u n i, (fun i j hij => hu n hij), by simp [u], by exact huend n⟩
              let Q : ℕ → HairerLiFBM.SemiDet.Partition 0 t := fun n =>
                ⟨2 * (n + 1), fun i => v n i, (fun i j hij => hv n hij), by
                  change v n 0 = 0
                  rw [hvfirst n 0 (by omega)]
                  simp [u], by exact hvend n⟩
              have hstepv : ∀ n k, v n (k + 1) - v n k ≤ 1 / (n + 1 : ℕ) := by
                intro n k
                have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
                have Ha : min (k + 1) (n + 1) ≤ min k (n + 1) + 1 := by omega
                have Hb : (k + 1) - (n + 1) ≤ (k - (n + 1)) + 1 := by omega
                have HaR : ((min (k + 1) (n + 1) : ℕ) : ℝ) - min k (n + 1) ≤ 1 := by
                  have H : ((min (k + 1) (n + 1) : ℕ) : ℝ) ≤ ((min k (n + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast Ha
                  linarith only [H]
                have HbR : (((k + 1) - (n + 1) : ℕ) : ℝ) - (k - (n + 1) : ℕ) ≤ 1 := by
                  have H : (((k + 1) - (n + 1) : ℕ) : ℝ) ≤ ((k - (n + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast Hb
                  linarith only [H]
                dsimp [v]
                apply (le_div_iff₀ hp).mpr
                field_simp
                have H1 := mul_le_mul_of_nonneg_left HaR hs.1
                have H2 := mul_le_mul_of_nonneg_left HbR (sub_nonneg.mpr hst)
                nlinarith only [H1, H2, ht.2]
              have hPmesh : ∀ n, (P n).mesh ≤ 1 / (n + 1 : ℕ) := by
                intro n
                apply ciSup_le
                intro i
                change u n (i.val + 1) - u n i.val ≤ _
                dsimp [u]
                have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
                apply (le_div_iff₀ hp).mpr
                field_simp
                push_cast
                nlinarith only [hs.2]
              have hQmesh : ∀ n, (Q n).mesh ≤ 1 / (n + 1 : ℕ) := by
                intro n
                apply ciSup_le
                intro i
                exact hstepv n i.val
              have hsmallmesh : Filter.Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
                simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
              have HP := hpartitionLimit z hz s hs P
                (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmallmesh
                  (fun n => hmeshnonneg (P n)) hPmesh)
              have HQ := hpartitionLimit z hz t ht Q
                (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmallmesh
                  (fun n => hmeshnonneg (Q n)) hQmesh)
              let A : ℝ → ℝ → Vec d := fun a b => f (z a) (x b - x a)
              have HP' : Filter.Tendsto (fun n => R A (u n) (n + 1)) Filter.atTop (nhds (z s - y0)) := by
                convert HP using 1
                funext n
                change (∑ k ∈ Finset.range (n + 1), A (u n k) (u n (k + 1))) =
                  ∑ k : Fin (n + 1), A (u n k) (u n (k.val + 1))
                exact (Fin.sum_univ_eq_sum_range (fun k => A (u n k) (u n (k + 1))) _).symm
              have HQ' : Filter.Tendsto (fun n => R A (v n) (2 * (n + 1))) Filter.atTop (nhds (z t - y0)) := by
                convert HQ using 1
                funext n
                change (∑ k ∈ Finset.range (2 * (n + 1)), A (v n k) (v n (k + 1))) =
                  ∑ k : Fin (2 * (n + 1)), A (v n k) (v n (k.val + 1))
                exact (Fin.sum_univ_eq_sum_range (fun k => A (v n k) (v n (k + 1))) _).symm
              have Hsplit : ∀ n, R A (v n) (2 * (n + 1)) = R A (u n) (n + 1) +
                  R A (fun k => s + (t - s) * k / (n + 1 : ℕ)) (n + 1) := by
                intro n
                dsimp [R]
                rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, Finset.sum_range_add]
                congr 1
                · apply Finset.sum_congr rfl
                  intro k hk
                  have hk' := Finset.mem_range.mp hk
                  rw [hvfirst n k (by omega), hvfirst n (k + 1) (by omega)]
                · apply Finset.sum_congr rfl
                  intro k hk
                  rw [hvsecond, show n + 1 + k + 1 = n + 1 + (k + 1) by omega, hvsecond]
              have H := HQ'.sub HP'
              simpa only [Hsplit, add_sub_cancel_left, sub_sub_sub_cancel_right] using H
            have hholderExists : ∀ z : ℝ → Vec d, YoungSolution alpha f x y0 z →
                ∃ M : ℝ, 0 < M ∧ HolderBound alpha M z := by
              intro z hz
              obtain ⟨q, hq, hcompat, hvar⟩ := hz.2.2.1
              obtain ⟨V, W, hW, hV, hvarV⟩ := hvarcontrol z q hq hvar
              have hVmono : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t → V s ≤ V t := by
                intro s hs t ht hst
                have H := hvarV s hs t ht hst
                have H0 := Real.rpow_nonneg (norm_nonneg (z t - z s)) q
                linarith only [H, H0]
              let θ : ℝ := alpha + 1 / q
              have hθ : 0 < θ := lt_trans zero_lt_one hcompat
              let K : ℝ := (2 : ℝ) ^ θ * youngK (θ / 2)
              let L : ℝ := K * (d * h * F1 * W ^ (1 / q) * C) * (2 : ℝ) ^ θ
              let M : ℝ := |h * F0 * C + L| + 1
              refine ⟨M, by dsimp [M]; positivity, ?_⟩
              intro s hs t ht hst
              let l : ℝ := t - s
              have hl : 0 < l := sub_pos.mpr hst
              let S := Set.Icc (0 : ℝ) 1
              let a : S := ⟨s, hs⟩
              let b : S := ⟨t, ht⟩
              let T : S → ℝ := fun r => (r : ℝ) / l + V r / W
              have hT : StrictMono T := by
                intro r u hru
                exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right hru hl)
                  (div_le_div_of_nonneg_right (hVmono r r.property u u.property hru.le) hW.le)
              have hcontrol : ∀ r u : S, r ≤ u →
                  (u : ℝ) - r ≤ l * (T u - T r) ∧ V u - V r ≤ W * (T u - T r) := by
                intro r u hru
                have H0 : 0 ≤ (u : ℝ) - r := sub_nonneg.mpr hru
                have HV0 : 0 ≤ V u - V r := sub_nonneg.mpr (hVmono r r.property u u.property hru)
                have Heq : T u - T r = ((u : ℝ) - r) / l + (V u - V r) / W := by dsimp [T]; ring
                rw [Heq]
                constructor
                · have H := mul_le_mul_of_nonneg_left (show ((u : ℝ) - r) / l ≤ ((u : ℝ) - r) / l + (V u - V r) / W from le_add_of_nonneg_right (div_nonneg HV0 hW.le)) hl.le
                  have Heql : l * (((u : ℝ) - r) / l) = (u : ℝ) - r := by field_simp
                  simpa only [Heql] using H
                · have H := mul_le_mul_of_nonneg_left (show (V u - V r) / W ≤ ((u : ℝ) - r) / l + (V u - V r) / W from le_add_of_nonneg_left (div_nonneg H0 hl.le)) hW.le
                  have HeqW : W * ((V u - V r) / W) = V u - V r := by field_simp
                  simpa only [HeqW] using H
              have hY : ∀ r u : S, r ≤ u → ‖z u - z r‖ ≤ W ^ (1 / q) * (T u - T r) ^ (1 / q) := by
                intro r u hru
                have Hp := (hvarV r r.property u u.property hru).trans (hcontrol r u hru).2
                have Hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) Hp (by positivity : 0 ≤ 1 / q)
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one,
                  Real.mul_rpow hW.le (sub_nonneg.mpr (hT.monotone hru))] at Hpow
                exact Hpow
              have hX : ∀ r u : S, r ≤ u → ‖x u - x r‖ ≤ C * l ^ alpha * (T u - T r) ^ alpha := by
                intro r u hru
                have H := (hxle r r.property u u.property hru).trans
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hru) (hcontrol r u hru).1 ha0.le) hC.le)
                simpa only [Real.mul_rpow hl.le (sub_nonneg.mpr (hT.monotone hru)), mul_assoc] using H
              let A : S → S → Vec d := fun r u => f (z r) (x u - x r)
              have hA : ∀ r u v : S, a ≤ r → r ≤ u → u ≤ v → v ≤ b →
                  ‖A r u + A u v - A r v‖ ≤ (d * h * F1 * W ^ (1 / q) * C * l ^ alpha) * (T v - T r) ^ θ := by
                intro r u v har hru huv hvb
                have Heq : A r u + A u v - A r v = (f (z u) - f (z r)) (x v - x u) := by
                  dsimp [A]
                  simp only [map_sub, sub_apply]
                  abel
                rw [Heq]
                rcases (hru.trans huv).eq_or_lt with heq | hlt
                · have : r = u := le_antisymm hru (heq ▸ huv)
                  subst v
                  subst u
                  simp [Real.zero_rpow hθ.ne']
                have Hp : 0 < T v - T r := sub_pos.mpr (hT hlt)
                have Hpow : (T u - T r) ^ (1 / q) * (T v - T u) ^ alpha ≤ (T v - T r) ^ θ := by
                  calc
                    _ ≤ (T v - T r) ^ (1 / q) * (T v - T r) ^ alpha := by
                      apply mul_le_mul
                      · exact Real.rpow_le_rpow (sub_nonneg.mpr (hT.monotone hru)) (by linarith only [hT.monotone huv]) (by positivity)
                      · exact Real.rpow_le_rpow (sub_nonneg.mpr (hT.monotone huv)) (by linarith only [hT.monotone hru]) ha0.le
                      · exact Real.rpow_nonneg (sub_nonneg.mpr (hT.monotone huv)) _
                      · exact Real.rpow_nonneg Hp.le _
                    _ = _ := by dsimp [θ]; rw [← Real.rpow_add Hp]; congr 1; ring
                calc
                  _ ≤ ‖f (z u) - f (z r)‖ * ‖x v - x u‖ := ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (d * h * F1 * (W ^ (1 / q) * (T u - T r) ^ (1 / q))) *
                      (C * l ^ alpha * (T v - T u) ^ alpha) := by
                    apply mul_le_mul
                    · exact (hflip _ _).trans (mul_le_mul_of_nonneg_left (hY r u hru) (by positivity))
                    · exact hX u v huv
                    · exact norm_nonneg _
                    · have Hp0 := Real.rpow_nonneg (sub_nonneg.mpr (hT.monotone hru)) (1 / q)
                      positivity
                  _ ≤ _ := by
                    have H := mul_le_mul_of_nonneg_left Hpow (show 0 ≤ d * h * F1 * W ^ (1 / q) * C * l ^ alpha by positivity)
                    nlinarith only [H]
              have HT : T b - T a ≤ 2 := by
                have Heq : T b - T a = 1 + (V t - V s) / W := by
                  dsimp [T, a, b]
                  field_simp [hW.ne', hl.ne']
                  dsimp [l]
                  ring
                rw [Heq]
                have Hfrac : (V t - V s) / W ≤ 1 := (div_le_one hW).mpr (by linarith only [(hV t ht).2, (hV s hs).1])
                linarith only [Hfrac]
              have Hbounds : ∀ n : ℕ,
                  ‖R (fun r u => f (z r) (x u - x r))
                    (fun k => s + (t - s) * k / (n + 1 : ℕ)) (n + 1) - f (z s) (x t - x s)‖ ≤ L * l ^ alpha := by
                intro n
                let w : ℕ → ℝ := fun k => s + l * min k (n + 1) / (n + 1 : ℕ)
                have hw : ∀ k, w k ∈ Set.Icc (0 : ℝ) 1 := by
                  intro k
                  have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
                  have Hfrac : ((min k (n + 1) : ℕ) : ℝ) / (n + 1 : ℕ) ≤ 1 :=
                    (div_le_one hp).mpr (by exact_mod_cast Nat.min_le_right k (n + 1))
                  constructor
                  · have hs0 := hs.1
                    dsimp [w]; positivity
                  · dsimp [w]
                    rw [mul_div_assoc]
                    have H := mul_le_mul_of_nonneg_left Hfrac hl.le
                    dsimp [l] at H
                    linarith only [H, ht.2]
                let u : ℕ → S := fun k => ⟨w k, hw k⟩
                have hu : Monotone u := by
                  intro i j hij
                  change w i ≤ w j
                  dsimp [w]
                  gcongr
                have hu0 : u 0 = a := by
                  apply Subtype.ext
                  dsimp [u, w, a]
                  rw [Nat.zero_min]
                  simp
                have hun : u (n + 1) = b := by
                  apply Subtype.ext
                  dsimp [u, w, b]
                  rw [min_self, mul_div_cancel_right₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
                  dsimp [l]; ring
                have H := hroughK θ hcompat T hT.monotone A a b
                  (d * h * F1 * W ^ (1 / q) * C * l ^ alpha) (by positivity) hA n u hu
                  (by rw [hu0]) (by rw [hun])
                rw [hu0, hun] at H
                have Hpow := Real.rpow_le_rpow (sub_nonneg.mpr (hT.monotone (show a ≤ b from hst.le))) HT hθ.le
                have HK0 : 0 ≤ K := by
                  dsimp [K, youngK]
                  have Hsum : 0 ≤ ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-2 * (θ / 2)) :=
                    tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
                  positivity
                have H' := H.trans (mul_le_mul_of_nonneg_left Hpow
                  (show 0 ≤ K * (d * h * F1 * W ^ (1 / q) * C * l ^ alpha) by positivity))
                have HR : R A u (n + 1) = R (fun r u => f (z r) (x u - x r))
                    (fun k => s + (t - s) * k / (n + 1 : ℕ)) (n + 1) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  have hk' := Finset.mem_range.mp hk
                  dsimp [A, u, w, l]
                  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
                rw [HR] at H'
                simpa only [A, a, b, L, K, mul_assoc, mul_comm, mul_left_comm] using H'
              have Hrem : ‖z t - z s - f (z s) (x t - x s)‖ ≤ L * l ^ alpha := by
                have H := ((hintervalLimit z hz s hs t ht hst.le).sub (tendsto_const_nhds (x := f (z s) (x t - x s)))).norm
                exact le_of_tendsto H (Filter.Eventually.of_forall Hbounds)
              have HA : ‖f (z s) (x t - x s)‖ ≤ h * F0 * C * l ^ alpha := by
                calc
                  _ ≤ ‖f (z s)‖ * ‖x t - x s‖ := ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (h * F0) * (C * l ^ alpha) := mul_le_mul (hfval _) (hx s hs t ht hst) (norm_nonneg _) (by positivity)
                  _ = _ := by ring
              have Htri : ‖z t - z s‖ ≤ ‖z t - z s - f (z s) (x t - x s)‖ + ‖f (z s) (x t - x s)‖ := by
                simpa only [sub_add_cancel] using norm_add_le
                  (z t - z s - f (z s) (x t - x s)) (f (z s) (x t - x s))
              have Habs : h * F0 * C + L ≤ M := by dsimp [M]; linarith only [le_abs_self (h * F0 * C + L)]
              have Hmul := mul_le_mul_of_nonneg_right Habs (Real.rpow_nonneg hl.le alpha)
              dsimp [l] at Hrem HA Hmul
              nlinarith only [Hrem, HA, Htri, Hmul]

            have hYoungEstimate : ∀ (z : ℝ → Vec d), YoungSolution alpha f x y0 z →
                ∀ (a b M : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b → 0 ≤ M →
                (∀ r u, a ≤ r → r ≤ u → u ≤ b → ‖z u - z r‖ ≤ M * (u - r) ^ alpha) →
                ‖z b - z a - f (z a) (x b - x a)‖ ≤
                  youngK alpha * (d * h * F1 * M * C) * (b - a) ^ (2 * alpha) := by
              intro z hz a b M ha hb hab hM hY
              rcases hab.eq_or_lt with rfl | hab
              · simp [Real.zero_rpow (by linarith : 2 * alpha ≠ 0)]
              let A : ℝ → ℝ → Vec d := fun r u => f (z r) (x u - x r)
              have hA := hdefect id z a b M hM monotone_id
                (fun r har hrb => ⟨ha.1.trans har, hrb.trans hb.2⟩) hY
              have Hbound : ∀ n : ℕ,
                  ‖R A (fun k => a + (b - a) * k / (n + 1 : ℕ)) (n + 1) - A a b‖ ≤
                    youngK alpha * (d * h * F1 * M * C) * (b - a) ^ (2 * alpha) := by
                intro n
                let u : ℕ → ℝ := fun k => a + (b - a) * min k (n + 1) / (n + 1 : ℕ)
                have hu : Monotone u := by
                  intro i j hij
                  dsimp [u]
                  gcongr
                have hu0 : u 0 = a := by
                  dsimp [u]
                  rw [Nat.zero_min]
                  simp
                have hun : u (n + 1) = b := by
                  dsimp [u]
                  rw [min_self, mul_div_cancel_right₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
                  ring
                have H := hfiniteK id monotone_id A a b (d * h * F1 * M * C) (by positivity) hA n u hu
                  (by rw [hu0]) (by rw [hun])
                rw [hu0, hun] at H
                have HR : R A u (n + 1) = R A (fun k => a + (b - a) * k / (n + 1 : ℕ)) (n + 1) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  have hk' := Finset.mem_range.mp hk
                  dsimp [u]
                  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
                simpa only [id_eq, HR] using H
              have H := ((hintervalLimit z hz a ha b hb hab.le).sub (tendsto_const_nhds (x := f (z a) (x b - x a)))).norm
              exact le_of_tendsto H (Filter.Eventually.of_forall Hbound)
            have hNpow : 2 * (youngK alpha * (d * h * F1 * C)) ≤ (N : ℝ) ^ alpha := by
              have Hb : 0 < 2 * d * h * C * youngK alpha * F1 := by positivity
              have Hceil : (2 * d * h * C * youngK alpha * F1) ^ (1 / alpha) ≤ (N : ℝ) := by
                dsimp [N]
                exact Nat.le_ceil _
              have H := Real.rpow_le_rpow (Real.rpow_nonneg Hb.le _) Hceil ha0.le
              rw [← Real.rpow_mul Hb.le, one_div_mul_cancel ha0.ne', Real.rpow_one] at H
              nlinarith only [H]
            let δN : ℝ := 1 / (N : ℝ)
            have hδN : 0 < δN := by dsimp [δN]; positivity
            have hδN1 : δN ≤ 1 := by dsimp [δN]; exact (div_le_one (by positivity)).mpr hNR
            have hsmallN : youngK alpha * (d * h * F1 * C) * δN ^ alpha ≤ 1 / 2 := by
              dsimp [δN]
              rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by positivity), Real.one_rpow, mul_one_div]
              apply (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < (N : ℝ)) alpha)).mpr
              nlinarith only [hNpow]
            refine ⟨hexists, ?_⟩
            intro z hz
            obtain ⟨M0, hM0, hzM0⟩ := hholderExists z hz
            let E : Set ℝ := {r | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
              s < t ∧ t - s ≤ δN ∧ r = ‖z t - z s‖ / (t - s) ^ alpha}
            have hne : E.Nonempty := by
              refine ⟨‖z δN - z 0‖ / δN ^ alpha, 0, by simp, δN, ⟨hδN.le, hδN1⟩, hδN, ?_, ?_⟩
              · simp
              · simp
            have hbd : BddAbove E := by
              refine ⟨M0, ?_⟩
              rintro r ⟨s, hs, t, ht, hst, hgap, rfl⟩
              exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)).mpr (hzM0 s hs t ht hst)
            let M : ℝ := sSup E
            have hM : 0 ≤ M := by
              obtain ⟨r, s, hs, t, ht, hst, hgap, rfl⟩ := hne
              exact (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)).trans
                (le_csSup hbd ⟨s, hs, t, ht, hst, hgap, rfl⟩)
            have hshort : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t → t - s ≤ δN →
                ‖z t - z s‖ ≤ M * (t - s) ^ alpha := by
              intro s hs t ht hst hgap
              rcases hst.eq_or_lt with rfl | hst
              · simp [Real.zero_rpow ha0.ne']
              exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)).mp
                (le_csSup hbd ⟨s, hs, t, ht, hst, hgap, rfl⟩)
            have hMupper : M ≤ h * F0 * C + M / 2 := by
              apply csSup_le hne
              rintro r ⟨s, hs, t, ht, hst, hgap, rfl⟩
              have Hr := hYoungEstimate z hz s t M hs ht hst.le hM
                (fun u v hsu huv hvt => hshort u ⟨hs.1.trans hsu, (huv.trans hvt).trans ht.2⟩
                  v ⟨hs.1.trans (hsu.trans huv), hvt.trans ht.2⟩ huv
                  (by linarith only [hsu, hvt, hgap]))
              have Hp : 0 < (t - s) ^ alpha := Real.rpow_pos_of_pos (sub_pos.mpr hst) _
              have Hc : youngK alpha * (d * h * F1 * C) * (t - s) ^ alpha ≤ 1 / 2 := by
                calc
                  _ ≤ youngK alpha * (d * h * F1 * C) * δN ^ alpha := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    exact Real.rpow_le_rpow (sub_pos.mpr hst).le hgap ha0.le
                  _ ≤ _ := hsmallN
              have Hmul := mul_le_mul_of_nonneg_right Hc (mul_nonneg hM Hp.le)
              have Hpow : (t - s) ^ (2 * alpha) = (t - s) ^ alpha * (t - s) ^ alpha := by
                rw [show 2 * alpha = alpha + alpha by ring, Real.rpow_add (sub_pos.mpr hst)]
              rw [Hpow] at Hr
              have HA : ‖f (z s) (x t - x s)‖ ≤ h * F0 * C * (t - s) ^ alpha := by
                calc
                  _ ≤ ‖f (z s)‖ * ‖x t - x s‖ := ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (h * F0) * (C * (t - s) ^ alpha) := mul_le_mul (hfval _) (hx s hs t ht hst) (norm_nonneg _) (by positivity)
                  _ = _ := by ring
              have Htri : ‖z t - z s‖ ≤ ‖z t - z s - f (z s) (x t - x s)‖ + ‖f (z s) (x t - x s)‖ := by
                simpa only [sub_add_cancel] using norm_add_le (z t - z s - f (z s) (x t - x s)) (f (z s) (x t - x s))
              apply (div_le_iff₀ Hp).mpr
              nlinarith only [Hmul, Hr, HA, Htri]
            have hMfinal : M ≤ 2 * h * F0 * C := by linarith only [hMupper]
            have hlocal : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t → t - s ≤ δN →
                ‖z t - z s‖ ≤ 2 * h * F0 * C * (t - s) ^ alpha := by
              intro s hs t ht hst hgap
              exact (hshort s hs t ht hst hgap).trans (mul_le_mul_of_nonneg_right hMfinal
                (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
            have hsharp : HolderBound alpha (Gstar1 d h alpha C F0 F1) z := by
              intro s hs t ht hst
              let u : Fin (N + 1) → ℝ := fun i => s + (t - s) * i.val / N
              have hu0 : u 0 = s := by simp [u]
              have hun : u (Fin.last N) = t := by
                dsimp [u]
                rw [mul_div_cancel_right₀ _ (by positivity : (N : ℝ) ≠ 0)]
                ring
              have hudom : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
                intro i
                have hfrac : 0 ≤ (i.val : ℝ) / N := by positivity
                have hfrac1 : (i.val : ℝ) / N ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.le_of_lt_succ i.isLt))
                constructor
                · dsimp [u]; rw [mul_div_assoc]; nlinarith only [hfrac, hs.1, hst]
                · dsimp [u]; rw [mul_div_assoc]; nlinarith only [hfrac1, ht.2, hst]
              have hustep : ∀ i : Fin N, u i.succ - u i.castSucc = (t - s) / N := by
                intro i
                dsimp [u]
                push_cast
                ring
              have hstepsmall : (t - s) / (N : ℝ) ≤ δN := by
                dsimp [δN]
                apply div_le_div_of_nonneg_right _ (by positivity)
                linarith only [hs.1, ht.2]
              have Htel : (∑ i : Fin N, (z (u i.succ) - z (u i.castSucc))) = z t - z s := by
                simpa only [Function.comp_def, hu0, hun] using htel N (z ∘ u)
              rw [← Htel]
              calc
                _ ≤ ∑ i : Fin N, ‖z (u i.succ) - z (u i.castSucc)‖ := norm_sum_le _ _
                _ ≤ ∑ i : Fin N, 2 * h * F0 * C * ((t - s) / N) ^ alpha := by
                  apply Finset.sum_le_sum
                  intro i hi
                  have hiorder : u i.castSucc ≤ u i.succ := by rw [← sub_nonneg, hustep]; positivity
                  simpa only [hustep] using hlocal _ (hudom _) _ (hudom _) hiorder (by rw [hustep]; exact hstepsmall)
                _ = Gstar1 d h alpha C F0 F1 * (t - s) ^ alpha := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  change (N : ℝ) * (2 * h * F0 * C * ((t - s) / N) ^ alpha) =
                    (2 * h * (N : ℝ) ^ (1 - alpha) * F0 * C) * (t - s) ^ alpha
                  rw [Real.div_rpow (sub_nonneg.mpr hst.le) (by positivity)]
                  have HN : (N : ℝ) ^ (1 - alpha) = (N : ℝ) / (N : ℝ) ^ alpha := by
                    rw [show 1 - alpha = 1 + -alpha by ring, Real.rpow_add (by positivity : 0 < (N : ℝ)),
                      Real.rpow_one, Real.rpow_neg (by positivity)]
                    ring
                  rw [HN]
                  ring
            intro s hs t ht hst
            refine ⟨hsharp s hs t ht hst, ?_⟩
            have H := hYoungEstimate z hz s t (Gstar1 d h alpha C F0 F1) hs ht hst.le hG0.le (by
              intro r u hsr hru hut
              rcases hru.eq_or_lt with rfl | hru
              · simp [Real.zero_rpow ha0.ne']
              · exact hsharp r ⟨hs.1.trans hsr, (hru.le.trans hut).trans ht.2⟩
                  u ⟨hs.1.trans (hsr.trans hru.le), hut.trans ht.2⟩ hru)
            simpa only [Gstar2, mul_assoc, mul_comm, mul_left_comm] using H
