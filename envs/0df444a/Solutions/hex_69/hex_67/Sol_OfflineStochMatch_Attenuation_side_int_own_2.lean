-- Prove2me | solution 2 for OfflineStochMatch.Attenuation.side_int_own
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:56:21.740954+00:00
-- url     : https://prove2.me/submissions/f3a9181b-7157-4a6d-ba2c-362728a2a000
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum
import Theorems.hex_65.hex_87.Thm_OfflineStochMatch_Attenuation_leibniz_lower
import Theorems.hex_93.hex_11.Thm_OfflineStochMatch_Attenuation_side_lc_ge3
import Theorems.hex_b9.hex_69.Thm_OfflineStochMatch_Attenuation_side_int_two

/- For n ≥ 3, combine and specialize the two reductions by Shuze Chen
   95b5abff-c3fc-45c3-b3a5-24ff4f32ad86 and e3897bad-24e0-4152-9455-839a50d8e207
   on Prove2Me (Apache-2.0). The patience-two proof takes a different route
   through the integrated bound with fractional probabilities. -/


namespace OfflineStochMatch.Attenuation.CstarAux

open intervalIntegral

noncomputable def I (i : ℕ) (K : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, v ^ i * Real.exp (-(v * K))

lemma int_exp_en0 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I i K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow]; ring

lemma int_exp_en1 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, v * Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I (i + 1) K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      v * Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow, pow_succ]; ring

/-- derivative of the exponential-type polynomial `Σ_{i ≤ m} t^i/i! g_i`. -/
lemma epoly_hasDerivAt (g : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ Finset.range (m + 1), t ^ i / (i.factorial : ℝ) * g i)
      (∑ i ∈ Finset.range m, t ^ i / (i.factorial : ℝ) * g (i + 1)) t := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const _ _
  | succ m ih =>
    have hterm : HasDerivAt (fun t => t ^ (m + 1) / ((m + 1).factorial : ℝ) * g (m + 1))
        (t ^ m / (m.factorial : ℝ) * g (m + 1)) t := by
      have h1 := ((hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ)).mul_const (g (m + 1))
      refine h1.congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have := ih.add hterm
    simp only [Finset.sum_range_succ] at this ⊢
    exact this

lemma I_nonneg (i : ℕ) (K : ℝ) : 0 ≤ I i K := by
  unfold I
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro v hv; exact mul_nonneg (pow_nonneg hv.1 _) (Real.exp_pos _).le

lemma I_succ_le (i : ℕ) (K : ℝ) : I (i + 1) K ≤ I i K := by
  unfold I
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (by fun_prop : Continuous fun v : ℝ => v ^ (i + 1) * Real.exp (-(v * K))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun v : ℝ => v ^ i * Real.exp (-(v * K))).intervalIntegrable _ _
  intro v hv
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hv.1 _) hv.2

/-- The `c`-dependent part of the local condition, as a polynomial in `c`. -/
noncomputable def LCc (A S T R K : ℝ) (m : ℕ) (c : ℝ) : ℝ :=
  -(1 + A) * (∑ i ∈ Finset.range (m + 2), (c * R) ^ i / (i.factorial : ℝ) * I i K)
    + S * (∑ i ∈ Finset.range (m + 2), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)
    - c * T * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)

lemma LCc_antitone (A S T R K : ℝ) (m : ℕ) (hS0 : 0 ≤ S) (hSA : S ≤ A) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    AntitoneOn (LCc A S T R K m) (Set.Ici 0) := by
  have hd : ∀ c, HasDerivAt (LCc A S T R K m)
      (R * (-(1 + A) * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)
        + S * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K)
        - c * T * (∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K))
        - T * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)) c := by
    intro c
    have hcR : HasDerivAt (fun c : ℝ => c * R) R c := by
      simpa using (hasDerivAt_id c).mul_const R
    have h1 := (epoly_hasDerivAt (fun i => I i K) (m + 1) (c * R)).comp c hcR
    have h2 := (epoly_hasDerivAt (fun i => I (i + 1) K) (m + 1) (c * R)).comp c hcR
    have h3 := (epoly_hasDerivAt (fun i => I (i + 1) K) m (c * R)).comp c hcR
    have h3' := ((hasDerivAt_id c).mul_const T).mul h3
    unfold LCc
    refine (((h1.const_mul (-(1 + A))).add (h2.const_mul S)).sub h3').congr_deriv ?_
    simp only [Function.comp, id]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun c _ => (hd c).continuousAt.continuousWithinAt
  · exact fun c _ => (hd c).differentiableAt.differentiableWithinAt
  · intro c hc
    rw [interior_Ici] at hc
    rw [(hd c).deriv]
    have hc0 : 0 ≤ c := le_of_lt hc
    set P := ∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K
    have hP : 0 ≤ P := Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (I_nonneg _ _)
    have hX : ∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K ≤ P :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (I_succ_le _ _) (by positivity)
    have hY : 0 ≤ ∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (I_nonneg _ _)
    have hX0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (I_nonneg _ _)
    have h1 : S * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K) ≤ S * P :=
      mul_le_mul_of_nonneg_left hX hS0
    have h2 : 0 ≤ c * T * (∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K) :=
      mul_nonneg (mul_nonneg hc0 hT) hY
    have h3 : -(1 + A) * P + S * P ≤ 0 := by nlinarith
    have h4 : 0 ≤ T * P := mul_nonneg hT hP
    nlinarith [mul_le_mul_of_nonneg_left (show -(1 + A) * P +
      S * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K)
      - c * T * (∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K) ≤ 0 by linarith) hR]

end OfflineStochMatch.Attenuation.CstarAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.CstarAux in
theorem lc_three {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (c : ℝ) (n : ℕ)
    (hn : 3 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (hc0 : 0 < c) (hc1 : c ≤ 1) (K Θ : ℝ)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hΘn : Θ ≤ (n : ℝ) - 1)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) +
      (1 - c) * ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)) ≤ 1) :
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by
  -- basic per-edge facts
  have hfacts : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ 1 ∧ 0 < 1 - p f * a f / 2 := by
    intro f hf
    obtain ⟨h0, h1⟩ := ha f hf
    have h1' : a f ≤ 1 := h1.trans (Real.exp_le_one_iff.2 (by linarith [(hp f hf).1]))
    refine ⟨h0, h1', ?_⟩
    nlinarith [(hp f hf).1, (hp f hf).2]
  set R := ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)) with hRdef
  set A := ∑ f ∈ D, a f with hA
  set S := ∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2 with hS
  set T := ∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) with hT
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun f hf => by
    obtain ⟨h0, -, hq⟩ := hfacts f hf
    exact mul_nonneg (by linarith [(hp f hf).2]) (div_nonneg h0 hq.le)
  have hkd : ∀ f ∈ D, 0 ≤ a f * (1 - a f) / (1 - p f * a f / 2) ^ 2 ∧
      a f * (1 - a f) / (1 - p f * a f / 2) ^ 2 ≤ a f := by
    intro f hf
    obtain ⟨h0, h1, hq⟩ := hfacts f hf
    refine ⟨div_nonneg (mul_nonneg h0 (by linarith)) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : 1 - a f ≤ (1 - p f * a f / 2) ^ 2 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 (hp f hf).2), sq_nonneg (p f * a f)]
    nlinarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun f hf => (hkd f hf).1
  have hSA : S ≤ A := Finset.sum_le_sum fun f hf => (hkd f hf).2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun f hf =>
    mul_nonneg (by linarith [(hp f hf).2]) (hkd f hf).1
  -- the critical c
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set cs : ℝ := if R ≤ ((m + 2 : ℕ) : ℝ) - 1 then 1 else (((m + 2 : ℕ) : ℝ) - 1) / R with hcs
  have hccs : c ≤ cs ∧ (1 - cs) * R ≤ (1 - c) * R := by
    have hle : c ≤ cs := by
      by_cases h : R ≤ ((m + 2 : ℕ) : ℝ) - 1
      · rw [hcs, if_pos h]; exact hc1
      · rw [hcs, if_neg h]
        push Not at h
        have hRp : 0 < R := lt_of_le_of_lt (by push_cast; linarith) h
        rw [le_div_iff₀ hRp]; rw [hΘ] at hΘn; linarith
    exact ⟨hle, by nlinarith⟩
  have key := side_lc_ge3 D a p (m + 2) hn hp ha R cs K (cs * R) rfl rfl hK rfl
    (by linarith [hccs.2])
  rw [hΘ]
  rw [int_exp_en0, int_exp_en1, int_exp_en1] at key ⊢
  have hmono := LCc_antitone A S T R K m hS0 hSA hT0 hR0 (Set.mem_Ici.2 hc0.le)
    (Set.mem_Ici.2 (hc0.le.trans hccs.1)) hccs.1
  unfold LCc at hmono
  simp only [show m + 2 - 1 = m + 1 by omega] at key ⊢
  linarith


namespace OfflineStochMatch.Attenuation.DynkinAux

variable {ι : Type} [DecidableEq ι]

/-- `Q α β D k = Σ_{F ⊆ D, |F| < k} ∏_F α ∏_{D \ F} β`. -/
noncomputable def Q (α β : ι → ℝ) (D : Finset ι) (k : ℕ) : ℝ :=
  ∑ F ∈ D.powerset.filter (fun F => F.card < k), (∏ f ∈ F, α f) * ∏ f ∈ D \ F, β f

lemma Q_empty (α β : ι → ℝ) (k : ℕ) : Q α β ∅ k = if 0 < k then 1 else 0 := by
  unfold Q
  rw [Finset.powerset_empty]
  by_cases h : 0 < k
  · rw [Finset.filter_singleton, if_pos (by simpa using h), if_pos h]; simp
  · rw [Finset.filter_singleton, if_neg (by simpa using h), if_neg h]; simp

lemma Q_insert (α β : ι → ℝ) (D : Finset ι) (g : ι) (hg : g ∉ D) (k : ℕ) :
    Q α β (insert g D) k = β g * Q α β D k + α g * Q α β D (k - 1) := by
  unfold Q
  rw [Finset.powerset_insert, Finset.filter_union, Finset.sum_union]
  · congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.mem_filter, Finset.mem_powerset] at hF
      have hgF : g ∉ F := fun h => hg (hF.1 h)
      have : insert g D \ F = insert g (D \ F) := by
        rw [Finset.insert_sdiff_of_notMem _ hgF]
      rw [this, Finset.prod_insert (by simp [hg])]
      ring
    · rw [Finset.filter_image, Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr
        · ext F
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF] at h2
            omega
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF]
            omega
        · intro F hF
          rw [Finset.mem_filter, Finset.mem_powerset] at hF
          have hgF : g ∉ F := fun h => hg (hF.1 h)
          rw [Finset.prod_insert hgF]
          have : insert g D \ insert g F = D \ F := by
            rw [Finset.insert_sdiff_insert]
            exact Finset.sdiff_insert_of_notMem hg F
          rw [this]; ring
      · intro F hF F' hF' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hF hF'
        have hgF : g ∉ F := fun h => hg (hF.1 h)
        have hgF' : g ∉ F' := fun h => hg (hF'.1 h)
        rw [← Finset.erase_insert hgF, ← Finset.erase_insert hgF']
        exact congrArg (fun S => Finset.erase S g) h
  · rw [Finset.disjoint_left]
    intro F h1 h2
    rw [Finset.mem_filter, Finset.mem_powerset] at h1
    rw [Finset.mem_filter, Finset.mem_image] at h2
    obtain ⟨F', _, rfl⟩ := h2.1
    exact hg (h1.1 (Finset.mem_insert_self g F'))

lemma Q_zero (β : ι → ℝ) (D : Finset ι) (k : ℕ) (hk : 0 < k) :
    Q (fun _ => 0) β D k = ∏ f ∈ D, β f := by
  induction D using Finset.induction_on generalizing k with
  | empty => rw [Q_empty, if_pos hk]; simp
  | insert g D hg ih => rw [Q_insert _ _ _ _ hg, ih k hk, Finset.prod_insert hg]; ring

lemma Q_scale (w α β : ι → ℝ) (D : Finset ι) (k : ℕ) :
    Q (fun f => w f * α f) (fun f => w f * β f) D k = (∏ f ∈ D, w f) * Q α β D k := by
  induction D using Finset.induction_on generalizing k with
  | empty => rw [Q_empty, Q_empty]; simp
  | insert g D hg ih =>
    rw [Q_insert _ _ _ _ hg, Q_insert _ _ _ _ hg, ih, ih, Finset.prod_insert hg]; ring

lemma Q_continuous {P : Type} [TopologicalSpace P] (α β : P → ι → ℝ)
    (hα : ∀ f, Continuous fun q => α q f) (hβ : ∀ f, Continuous fun q => β q f)
    (D : Finset ι) (k : ℕ) : Continuous fun q => Q (α q) (β q) D k := by
  unfold Q
  apply continuous_finsetSum
  intro F _
  exact (continuous_finsetProd _ fun f _ => hα f).mul (continuous_finsetProd _ fun f _ => hβ f)

lemma Q_hasDerivAt (cc β : ι → ℝ) (x : ℝ) (D : Finset ι) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => Q (fun f => (x - s) * cc f) β D k)
      (-∑ f ∈ D, cc f * Q (fun f => (x - s) * cc f) β (D.erase f) (k - 1)) s := by
  induction D using Finset.induction_on generalizing k with
  | empty =>
    simp only [Q_empty, Finset.sum_empty, neg_zero]
    exact hasDerivAt_const _ _
  | insert g D hg ih =>
    have hfun : (fun s => Q (fun f => (x - s) * cc f) β (insert g D) k) =
        fun s => β g * Q (fun f => (x - s) * cc f) β D k +
          ((x - s) * cc g) * Q (fun f => (x - s) * cc f) β D (k - 1) := by
      funext s; rw [Q_insert _ _ _ _ hg]
    rw [hfun]
    have h1 := (ih k).const_mul (β g)
    have h2 := ((((hasDerivAt_id s).const_sub x).mul_const (cc g))).mul (ih (k - 1))
    refine (h1.add h2).congr_deriv ?_
    rw [Finset.sum_insert hg, Finset.erase_insert hg]
    have : ∀ f ∈ D, cc f * Q (fun f => (x - s) * cc f) β ((insert g D).erase f) (k - 1) =
        β g * (cc f * Q (fun f => (x - s) * cc f) β (D.erase f) (k - 1)) +
          (x - s) * cc g * (cc f * Q (fun f => (x - s) * cc f) β (D.erase f) (k - 1 - 1)) := by
      intro f hf
      have hfg : f ≠ g := fun h => hg (h ▸ hf)
      rw [Finset.erase_insert_of_ne hfg.symm, Q_insert _ _ _ _ (fun h => hg (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [id]
    ring

end OfflineStochMatch.Attenuation.DynkinAux


namespace OfflineStochMatch.Attenuation.DynkinAux

open intervalIntegral

/-- Differentiation under the integral sign with fixed limits. -/
theorem leibniz_fixed (g g' : ℝ → ℝ → ℝ) (a b s0 : ℝ)
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hg' : Continuous (fun q : ℝ × ℝ => g' q.1 q.2))
    (hd : ∀ s x, HasDerivAt (fun s => g s x) (g' s x) s) :
    HasDerivAt (fun s => ∫ x in a..b, g s x) (∫ x in a..b, g' s0 x) s0 := by
  have hbox : IsCompact (Set.Icc (s0 - 1) (s0 + 1) ×ˢ Set.uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hg'.continuousOn
  have hgc : ∀ s, Continuous (g s) := fun s =>
    hg.comp (Continuous.prodMk continuous_const continuous_id)
  have hgc' : ∀ s, Continuous (g' s) := fun s =>
    hg'.comp (Continuous.prodMk continuous_const continuous_id)
  have hball : Metric.ball s0 1 ∈ nhds s0 := Metric.ball_mem_nhds _ one_pos
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) hball ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun s => (hgc s).aestronglyMeasurable
  · exact (hgc s0).intervalIntegrable _ _
  · exact (hgc' s0).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x hx s hs => ?_
    apply hC (s, x)
    refine ⟨?_, Set.uIoc_subset_uIcc hx⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x _ s _ => hd s x

/-- `I i K = ∫_0^1 v^i e^{-vK} dv`. -/
noncomputable def I (i : ℕ) (K : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, v ^ i * Real.exp (-(v * K))

lemma I_hasDerivAt (i : ℕ) (K : ℝ) : HasDerivAt (I i) (-I (i + 1) K) K := by
  unfold I
  have := leibniz_fixed (fun K v => v ^ i * Real.exp (-(v * K)))
    (fun K v => -(v ^ (i + 1) * Real.exp (-(v * K)))) 0 1 K (by fun_prop) (by fun_prop)
    (fun K v => by
      have h := (((hasDerivAt_id K).const_mul v).neg.exp).const_mul (v ^ i)
      refine h.congr_deriv ?_
      simp only [id, Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_neg] at this
  exact this

/-- `Ψ_{m+1}(K, Θ) = Σ_{i ≤ m} Θ^i / i! · I_i(K)`, and its derivative along a path. -/
lemma Psi_hasDerivAt (K Θ : ℝ → ℝ) (K' Θ' s : ℝ) (hK : HasDerivAt K K' s)
    (hΘ : HasDerivAt Θ Θ' s) (m : ℕ) :
    HasDerivAt (fun s => ∑ i ∈ Finset.range (m + 1), Θ s ^ i / (i.factorial : ℝ) * I i (K s))
      (-K' * ∑ i ∈ Finset.range (m + 1), Θ s ^ i / (i.factorial : ℝ) * I (i + 1) (K s) +
        Θ' * ∑ i ∈ Finset.range m, Θ s ^ i / (i.factorial : ℝ) * I (i + 1) (K s)) s := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have := (I_hasDerivAt 0 (K s)).comp s hK
    refine this.congr_deriv ?_
    ring
  | succ m ih =>
    have hterm : HasDerivAt (fun s => Θ s ^ (m + 1) / ((m + 1).factorial : ℝ) * I (m + 1) (K s))
        (Θ s ^ m / (m.factorial : ℝ) * Θ' * I (m + 1) (K s) +
          Θ s ^ (m + 1) / ((m + 1).factorial : ℝ) * (-I (m + 2) (K s) * K')) s := by
      have h1 := ((hΘ.pow (m + 1)).div_const ((m + 1).factorial : ℝ))
      have h2 := (I_hasDerivAt (m + 1) (K s)).comp s hK
      refine (h1.mul h2).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      simp only [Function.comp, Pi.pow_apply]
      field_simp
    have := ih.add hterm
    simp only [Finset.sum_range_succ] at this ⊢
    refine this.congr_deriv ?_
    ring

/-- The state `a(s) = u (1-s)/(1-us)` of an edge at physical time `s`. -/
noncomputable def st (u s : ℝ) : ℝ := u * (1 - s) / (1 - u * s)

lemma st_hasDerivAt (u s : ℝ) (hs : 1 - s ≠ 0) (hus : 1 - u * s ≠ 0) :
    HasDerivAt (st u) (-(st u s * (1 - st u s)) / (1 - s)) s := by
  unfold st
  have h := (((hasDerivAt_id s).const_sub 1).const_mul u).div
    (((hasDerivAt_id s).const_mul u).const_sub 1) hus
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `κ(a) = a / (1 - p a / 2)` along the flow. -/
lemma kap_hasDerivAt (p u s : ℝ) (hs : 1 - s ≠ 0) (hus : 1 - u * s ≠ 0)
    (hk : 1 - p * st u s / 2 ≠ 0) :
    HasDerivAt (fun s => st u s / (1 - p * st u s / 2))
      (-(st u s * (1 - st u s) / (1 - p * st u s / 2) ^ 2) / (1 - s)) s := by
  have ha := st_hasDerivAt u s hs hus
  have h := ha.div ((ha.const_mul p).div_const 2 |>.const_sub 1) hk
  refine h.congr_deriv ?_
  field_simp
  ring

end OfflineStochMatch.Attenuation.DynkinAux


namespace OfflineStochMatch.Attenuation.DynkinAux

open intervalIntegral

variable {ι : Type} [DecidableEq ι]

lemma Q_congr (α α' β β' : ι → ℝ) (D : Finset ι) (k : ℕ) (hα : ∀ f ∈ D, α f = α' f)
    (hβ : ∀ f ∈ D, β f = β' f) : Q α β D k = Q α' β' D k := by
  unfold Q
  apply Finset.sum_congr rfl
  intro F hF
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  rw [Finset.prod_congr rfl (fun f hf => hα f (hF.1 hf)),
    Finset.prod_congr rfl (fun f hf => hβ f (Finset.sdiff_subset hf))]

/-- Substitution `x = s + (1-s) v` and factorisation into the state at time `s`. -/
lemma int_shift (u p : ι → ℝ) (D : Finset ι) (k : ℕ) (s : ℝ) (hs : s < 1)
    (hw : ∀ f ∈ D, 1 - u f * s ≠ 0) :
    ∫ x in s..1, Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) D k =
      (1 - s) * (∏ f ∈ D, (1 - u f * s)) *
        ∫ v in (0:ℝ)..1, Q (fun g => v * (1 - p g) * st (u g) s) (fun g => 1 - v * st (u g) s) D k := by
  have h1s : (1 - s) ≠ 0 := by intro h; linarith
  have := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun x => Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) D k) h1s s
  rw [mul_zero, zero_add, mul_one, show 1 - s + s = 1 by ring, smul_eq_mul] at this
  have key : ∫ x in s..1, Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) D k =
      (1 - s) * ∫ v in (0:ℝ)..1,
        Q (fun f => ((1 - s) * v + s - s) * (u f * (1 - p f))) (fun f => 1 - ((1 - s) * v + s) * u f) D k := by
    rw [this]; field_simp
  rw [key, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [← Q_scale (fun f => 1 - u f * s)]
  apply Q_congr
  · intro f hf
    have hst : st (u f) s * (1 - u f * s) = u f * (1 - s) := by
      unfold st; exact div_mul_cancel₀ _ (hw f hf)
    linear_combination (-(v * (1 - p f))) * hst
  · intro f hf
    have hst : st (u f) s * (1 - u f * s) = u f * (1 - s) := by
      unfold st; exact div_mul_cancel₀ _ (hw f hf)
    linear_combination v * hst


/-- `κ` of edge `f` at time `s`. -/
noncomputable def kp (u p : ι → ℝ) (f : ι) (s : ℝ) : ℝ := st (u f) s / (1 - p f * st (u f) s / 2)

noncomputable def Kf (u p : ι → ℝ) (D : Finset ι) (s : ℝ) : ℝ := ∑ f ∈ D, kp u p f s

noncomputable def Th (u p : ι → ℝ) (D : Finset ι) (c s : ℝ) : ℝ :=
  c * ∑ f ∈ D, (1 - p f) * kp u p f s

noncomputable def Psi (u p : ι → ℝ) (D : Finset ι) (c : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), Th u p D c s ^ i / (i.factorial : ℝ) * I i (Kf u p D s)

noncomputable def Hf (u p : ι → ℝ) (D : Finset ι) (c : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  (∫ x in s..1, Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) D (m + 1)) -
    (1 - s) * (∏ f ∈ D, (1 - u f * s)) * Psi u p D c m s

/-- The local condition at the state `a`. -/
noncomputable def LCs (u p : ι → ℝ) (D : Finset ι) (c : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  1 - (1 + ∑ f ∈ D, st (u f) s) * Psi u p D c m s
    + (∑ f ∈ D, st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2) *
        (∑ i ∈ Finset.range (m + 1), Th u p D c s ^ i / (i.factorial : ℝ) * I (i + 1) (Kf u p D s))
    - c * (∑ f ∈ D, (1 - p f) * (st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2)) *
        (∑ i ∈ Finset.range m, Th u p D c s ^ i / (i.factorial : ℝ) * I (i + 1) (Kf u p D s))
    + ∑ f ∈ D, (1 - p f) * st (u f) s *
        ∫ v in (0:ℝ)..1, Q (fun g => v * (1 - p g) * st (u g) s) (fun g => 1 - v * st (u g) s)
          (D.erase f) m

lemma st_bounds (u s : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < 1 - u * s ∧ 0 ≤ st u s ∧ st u s ≤ u := by
  have hw : 0 < 1 - u * s := by nlinarith
  refine ⟨hw, ?_, ?_⟩
  · unfold st; apply div_nonneg _ hw.le; nlinarith
  · unfold st; rw [div_le_iff₀ hw]; nlinarith [mul_nonneg (mul_nonneg hu0 hs0) (sub_nonneg.2 hu1)]

theorem Hf_hasDerivAt (u p : ι → ℝ) (D : Finset ι) (c : ℝ) (m : ℕ) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hu : ∀ f ∈ D, 0 ≤ u f ∧ u f ≤ 1)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1) :
    HasDerivAt (Hf u p D c m) (-(∏ f ∈ D, (1 - u f * s)) * LCs u p D c m s) s := by
  have h1s : (1 - s) ≠ 0 := by intro h; linarith
  have hw : ∀ f ∈ D, 1 - u f * s ≠ 0 := fun f hf =>
    (st_bounds (u f) s (hu f hf).1 (hu f hf).2 hs0 hs1).1.ne'
  have hk : ∀ f ∈ D, 1 - p f * st (u f) s / 2 ≠ 0 := by
    intro f hf
    obtain ⟨-, h0, h1⟩ := st_bounds (u f) s (hu f hf).1 (hu f hf).2 hs0 hs1
    have := (hp f hf).2; have := (hp f hf).1; have := (hu f hf).2
    have : p f * st (u f) s ≤ 1 := by nlinarith
    intro h; linarith
  -- part 1: the integral
  have hP1 := leibniz_lower
    (fun s x => Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) D (m + 1))
    (fun s x => -∑ f ∈ D, (u f * (1 - p f)) *
      Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) (D.erase f) (m + 1 - 1))
    1 s
    (Q_continuous (P := ℝ × ℝ) (fun q f => (q.2 - q.1) * (u f * (1 - p f))) (fun q f => 1 - q.2 * u f)
      (fun f => by fun_prop) (fun f => by fun_prop) D (m + 1))
    ((continuous_finsetSum _ fun f _ => continuous_const.mul
      (Q_continuous (P := ℝ × ℝ) (fun q f => (q.2 - q.1) * (u f * (1 - p f)))
        (fun q f => 1 - q.2 * u f)
        (fun f => by fun_prop) (fun f => by fun_prop) (D.erase f) (m + 1 - 1))).neg)
    (fun s x => Q_hasDerivAt (fun f => u f * (1 - p f)) (fun f => 1 - x * u f) x D (m + 1) s)
  simp only [Nat.add_sub_cancel] at hP1
  have hval1 : -Q (fun f => (s - s) * (u f * (1 - p f))) (fun f => 1 - s * u f) D (m + 1) +
      ∫ x in s..1, -∑ f ∈ D, (u f * (1 - p f)) *
        Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) (D.erase f) m =
      -(∏ f ∈ D, (1 - u f * s)) - ∑ f ∈ D, (u f * (1 - p f)) *
        ((1 - s) * (∏ g ∈ D.erase f, (1 - u g * s)) *
          ∫ v in (0:ℝ)..1, Q (fun g => v * (1 - p g) * st (u g) s) (fun g => 1 - v * st (u g) s)
            (D.erase f) m) := by
    simp only [sub_self, zero_mul]
    rw [Q_zero _ _ _ (by omega), intervalIntegral.integral_neg,
      intervalIntegral.integral_finsetSum (f := fun f x => u f * (1 - p f) *
        Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) (D.erase f) m)
        (fun f _ => (continuous_const.mul
        (Q_continuous (P := ℝ) (fun x f => (x - s) * (u f * (1 - p f))) (fun x f => 1 - x * u f)
          (fun f => by fun_prop) (fun f => by fun_prop) (D.erase f) m)).intervalIntegrable _ _)]
    rw [sub_eq_add_neg]
    congr 1
    · congr 1; apply Finset.prod_congr rfl; intro f _; ring
    · congr 1
      apply Finset.sum_congr rfl
      intro f hf
      rw [intervalIntegral.integral_const_mul,
        int_shift u p (D.erase f) m s hs1 (fun g hg => hw g (Finset.mem_of_mem_erase hg))]
  rw [hval1] at hP1
  -- part 2: the product
  have hPi : HasDerivAt (fun s => ∏ f ∈ D, (1 - u f * s))
      (∑ f ∈ D, (∏ j ∈ D.erase f, (1 - u j * s)) • (-u f)) s :=
    HasDerivAt.fun_finsetProd (fun f _ =>
      (((hasDerivAt_id s).const_mul (u f)).const_sub 1).congr_deriv (by simp))
  have hK : HasDerivAt (Kf u p D)
      (∑ f ∈ D, -(st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2) / (1 - s)) s := by
    unfold Kf kp
    exact HasDerivAt.fun_sum (fun f hf => kap_hasDerivAt (p f) (u f) s h1s (hw f hf) (hk f hf))
  have hΘ : HasDerivAt (Th u p D c)
      (c * ∑ f ∈ D, (1 - p f) *
        (-(st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2) / (1 - s))) s := by
    unfold Th kp
    exact (HasDerivAt.fun_sum (fun f hf =>
      (kap_hasDerivAt (p f) (u f) s h1s (hw f hf) (hk f hf)).const_mul (1 - p f))).const_mul c
  have hPsi := Psi_hasDerivAt (Kf u p D) (Th u p D c) _ _ s hK hΘ m
  have hM := (((hasDerivAt_id s).const_sub 1).mul hPi).mul hPsi
  have hH := hP1.sub hM
  unfold Hf
  refine hH.congr_deriv ?_
  -- algebra
  have hF1 : ∑ f ∈ D, (u f * (1 - p f)) *
        ((1 - s) * (∏ g ∈ D.erase f, (1 - u g * s)) *
          ∫ v in (0:ℝ)..1, Q (fun g => v * (1 - p g) * st (u g) s) (fun g => 1 - v * st (u g) s)
            (D.erase f) m) =
      (∏ f ∈ D, (1 - u f * s)) * ∑ f ∈ D, (1 - p f) * st (u f) s *
        ∫ v in (0:ℝ)..1, Q (fun g => v * (1 - p g) * st (u g) s) (fun g => 1 - v * st (u g) s)
          (D.erase f) m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    have hst : st (u f) s * (1 - u f * s) = u f * (1 - s) := by
      unfold st; exact div_mul_cancel₀ _ (hw f hf)
    rw [← Finset.mul_prod_erase D (fun g => 1 - u g * s) hf]
    linear_combination (-(∏ g ∈ D.erase f, (1 - u g * s)) * (1 - p f) *
      ∫ v in (0:ℝ)..1, Q (fun g => v * (1 - p g) * st (u g) s) (fun g => 1 - v * st (u g) s)
          (D.erase f) m) * hst
  have hF2 : (1 - s) * ∑ f ∈ D, (∏ j ∈ D.erase f, (1 - u j * s)) • (-u f) =
      -(∏ f ∈ D, (1 - u f * s)) * ∑ f ∈ D, st (u f) s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    have hst : st (u f) s * (1 - u f * s) = u f * (1 - s) := by
      unfold st; exact div_mul_cancel₀ _ (hw f hf)
    rw [← Finset.mul_prod_erase D (fun g => 1 - u g * s) hf, smul_eq_mul]
    linear_combination (∏ g ∈ D.erase f, (1 - u g * s)) * hst
  have hK' : (1 - s) *
      ∑ f ∈ D, -(st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2) / (1 - s) =
      -∑ f ∈ D, st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f _
    field_simp
  have hΘ' : (1 - s) * (c * ∑ f ∈ D, (1 - p f) *
        (-(st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2) / (1 - s))) =
      -(c * ∑ f ∈ D, (1 - p f) * (st (u f) s * (1 - st (u f) s) / (1 - p f * st (u f) s / 2) ^ 2)) := by
    rw [show ∀ X : ℝ, (1 - s) * (c * X) = c * ((1 - s) * X) by intro X; ring, neg_mul_eq_mul_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f _
    field_simp
  unfold LCs Psi
  simp only [id, Pi.mul_apply, smul_eq_mul] at hF2 ⊢
  linear_combination (-1 : ℝ) * hF1 - (∑ i ∈ Finset.range (m + 1),
      Th u p D c s ^ i / (i.factorial : ℝ) * I i (Kf u p D s)) * hF2
    + (∏ f ∈ D, (1 - u f * s)) * (∑ i ∈ Finset.range (m + 1),
      Th u p D c s ^ i / (i.factorial : ℝ) * I (i + 1) (Kf u p D s)) * hK'
    - (∏ f ∈ D, (1 - u f * s)) * (∑ i ∈ Finset.range m,
      Th u p D c s ^ i / (i.factorial : ℝ) * I (i + 1) (Kf u p D s)) * hΘ'

end OfflineStochMatch.Attenuation.DynkinAux


namespace OfflineStochMatch.Attenuation.DynkinAux

open intervalIntegral

variable {ι : Type} [DecidableEq ι]

lemma Q_nonneg (α β : ι → ℝ) (D : Finset ι) (k : ℕ) (hα : ∀ f ∈ D, 0 ≤ α f)
    (hβ : ∀ f ∈ D, 0 ≤ β f) : 0 ≤ Q α β D k := by
  unfold Q
  apply Finset.sum_nonneg
  intro F hF
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  exact mul_nonneg (Finset.prod_nonneg fun f hf => hα f (hF.1 hf))
    (Finset.prod_nonneg fun f hf => hβ f (Finset.sdiff_subset hf))

lemma I_le_one (i : ℕ) (K : ℝ) (hK : 0 ≤ K) : I i K ≤ 1 := by
  unfold I
  have : ∫ v in (0:ℝ)..1, v ^ i * Real.exp (-(v * K)) ≤ ∫ v in (0:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous fun v : ℝ => v ^ i * Real.exp (-(v * K))).intervalIntegrable _ _
    · exact intervalIntegrable_const
    intro v hv
    have h1 : v ^ i ≤ 1 := pow_le_one₀ hv.1 hv.2
    have h2 : Real.exp (-(v * K)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hv.1])
    calc v ^ i * Real.exp (-(v * K)) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := by ring
  simpa using this

lemma Psi_le (u p : ι → ℝ) (D : Finset ι) (c : ℝ) (m : ℕ) (s T : ℝ)
    (hK : 0 ≤ Kf u p D s) (hT0 : 0 ≤ Th u p D c s) (hT : Th u p D c s ≤ T) :
    Psi u p D c m s ≤ ∑ i ∈ Finset.range (m + 1), T ^ i / (i.factorial : ℝ) := by
  unfold Psi
  apply Finset.sum_le_sum
  intro i _
  have hI := I_le_one i _ hK
  have hI0 : 0 ≤ I i (Kf u p D s) := by
    unfold I
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv; exact mul_nonneg (pow_nonneg hv.1 _) (Real.exp_pos _).le
  have h1 : Th u p D c s ^ i / (i.factorial : ℝ) ≤ T ^ i / (i.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hT0 hT i) (by positivity)
  calc Th u p D c s ^ i / (i.factorial : ℝ) * I i (Kf u p D s)
      ≤ T ^ i / (i.factorial : ℝ) * 1 :=
        mul_le_mul h1 hI hI0 (by have := hT0.trans hT; positivity)
    _ = _ := by ring

/-- Main consequence of the Dynkin argument: `H(0) ≥ 0`. -/
theorem Hf_zero_nonneg (u p : ι → ℝ) (D : Finset ι) (c : ℝ) (m : ℕ) (T : ℝ)
    (hu : ∀ f ∈ D, 0 ≤ u f ∧ u f ≤ 1) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (hKT : ∀ s ∈ Set.Ico (0:ℝ) 1, 0 ≤ Kf u p D s ∧ 0 ≤ Th u p D c s ∧ Th u p D c s ≤ T)
    (hLC : ∀ s ∈ Set.Ico (0:ℝ) 1, 0 ≤ LCs u p D c m s) :
    0 ≤ Hf u p D c m 0 := by
  have hder : ∀ s ∈ Set.Ico (0:ℝ) 1,
      HasDerivAt (Hf u p D c m) (-(∏ f ∈ D, (1 - u f * s)) * LCs u p D c m s) s :=
    fun s hs => Hf_hasDerivAt u p D c m s hs.1 hs.2 hu hp
  have hPi : ∀ s ∈ Set.Ico (0:ℝ) 1, 0 ≤ ∏ f ∈ D, (1 - u f * s) := fun s hs =>
    Finset.prod_nonneg fun f hf =>
      (st_bounds (u f) s (hu f hf).1 (hu f hf).2 hs.1 hs.2).1.le
  have hanti : AntitoneOn (Hf u p D c m) (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · exact fun s hs => (hder s hs).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun s hs => (hder s ⟨hs.1.le, hs.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro s hs
      rw [(hder s ⟨hs.1.le, hs.2⟩).deriv]
      have := hPi s ⟨hs.1.le, hs.2⟩
      have := hLC s ⟨hs.1.le, hs.2⟩
      nlinarith
  set B := ∑ i ∈ Finset.range (m + 1), T ^ i / (i.factorial : ℝ)
  have hB : 0 ≤ B := by
    have := (hKT 0 ⟨le_rfl, one_pos⟩)
    have hT0 : 0 ≤ T := this.2.1.trans this.2.2
    positivity
  have hlow : ∀ s ∈ Set.Ico (0:ℝ) 1, -((1 - s) * B) ≤ Hf u p D c m s := by
    intro s hs
    obtain ⟨hK0, hT0, hT⟩ := hKT s hs
    have hPsi := Psi_le u p D c m s T hK0 hT0 hT
    have hPsi0 : 0 ≤ Psi u p D c m s := by
      unfold Psi
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (by positivity)
      unfold I
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro v hv; exact mul_nonneg (pow_nonneg hv.1 _) (Real.exp_pos _).le
    have hP1 : ∏ f ∈ D, (1 - u f * s) ≤ 1 := by
      apply Finset.prod_le_one
      · intro f hf; exact (st_bounds (u f) s (hu f hf).1 (hu f hf).2 hs.1 hs.2).1.le
      · intro f hf; have := (hu f hf).1; nlinarith [hs.1]
    have hint : 0 ≤ ∫ x in s..1, Q (fun f => (x - s) * (u f * (1 - p f))) (fun f => 1 - x * u f) D (m + 1) := by
      apply intervalIntegral.integral_nonneg hs.2.le
      intro x hx
      apply Q_nonneg
      · intro f hf
        have h1 := (hu f hf).1; have h2 := (hp f hf).2
        exact mul_nonneg (by linarith [hx.1]) (mul_nonneg h1 (by linarith))
      · intro f hf
        have := (hu f hf).2; have := (hu f hf).1
        nlinarith [hx.1, hx.2, hs.1]
    unfold Hf
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    have := mul_le_mul hP1 hPsi hPsi0 zero_le_one
    have h2 : (1 - s) * (∏ f ∈ D, (1 - u f * s)) * Psi u p D c m s ≤ (1 - s) * B := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) h1s
    linarith
  by_contra hneg
  push Not at hneg
  set h0 := Hf u p D c m 0
  -- choose s close to 1
  set t := min (1 / 2) (-h0 / (2 * (B + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hs : 1 - t ∈ Set.Ico (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 := hlow (1 - t) hs
  have h2 := hanti ⟨le_rfl, one_pos⟩ hs (by linarith : (0:ℝ) ≤ 1 - t)
  have h3 : t * B ≤ -h0 / 2 := by
    have : t ≤ -h0 / (2 * (B + 1)) := min_le_right _ _
    calc t * B ≤ t * (B + 1) := by nlinarith
      _ ≤ -h0 / (2 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = -h0 / 2 := by field_simp
  simp only [sub_sub_cancel] at h1
  linarith

end OfflineStochMatch.Attenuation.DynkinAux


namespace OfflineStochMatch.Attenuation.DynkinAux

open intervalIntegral

lemma int_exp_en0 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I i K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow]; ring

lemma int_exp_en1 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, v * Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I (i + 1) K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      v * Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow, pow_succ]; ring

lemma kap_mono (p a a' : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (haa : a ≤ a')
    (ha1 : a' ≤ 1) : 0 ≤ a / (1 - p * a / 2) ∧ a / (1 - p * a / 2) ≤ a' / (1 - p * a' / 2) := by
  have h1 : 0 < 1 - p * a / 2 := by nlinarith
  have h2 : 0 < 1 - p * a' / 2 := by nlinarith
  refine ⟨div_nonneg ha0 h1.le, ?_⟩
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

end OfflineStochMatch.Attenuation.DynkinAux

namespace OfflineStochMatch.Attenuation.OwnAux

/-- The Poisson cdf `μ ↦ Pr[Pois(μ) < n]` is nonincreasing on `[0, ∞)`. -/
theorem pois_cdf_antitone (n : ℕ) :
    AntitoneOn (fun μ : ℝ => ∑ k ∈ Finset.range n, Real.exp (-μ) * μ ^ k / (k.factorial : ℝ))
      (Set.Ici 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro a _ b _ _; simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  have hd : ∀ μ : ℝ, HasDerivAt
      (fun μ : ℝ => ∑ k ∈ Finset.range (m + 1), Real.exp (-μ) * μ ^ k / (k.factorial : ℝ))
      (-(Real.exp (-μ) * μ ^ m / (m.factorial : ℝ))) μ := by
    intro μ
    induction m with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact (hasDerivAt_neg μ).exp.congr_deriv (by ring)
    | succ m ih =>
      have heq : (fun μ : ℝ => ∑ k ∈ Finset.range (m + 1 + 1),
          Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)) =
          fun μ => (∑ k ∈ Finset.range (m + 1), Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)) +
            Real.exp (-μ) * μ ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        funext μ; rw [Finset.sum_range_succ]
      rw [heq]
      have h2 : HasDerivAt (fun μ : ℝ => Real.exp (-μ) * μ ^ (m + 1) / ((m + 1).factorial : ℝ))
          ((Real.exp (-μ) * (-1) * μ ^ (m + 1) +
            Real.exp (-μ) * (((m + 1 : ℕ) : ℝ) * μ ^ m)) / ((m + 1).factorial : ℝ)) μ := by
        have a1 := (hasDerivAt_neg μ).exp
        have a2 := hasDerivAt_pow (m + 1) μ
        refine ((a1.mul a2).div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
        simp
      refine (ih.add h2).congr_deriv ?_
      rw [Nat.factorial_succ]
      have hk : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact (continuous_iff_continuousAt.2 fun μ => (hd μ).continuousAt).continuousOn
  · exact fun μ _ => (hd μ).differentiableAt.differentiableWithinAt
  · intro μ hμ
    rw [interior_Ici] at hμ
    rw [(hd μ).deriv]
    have : 0 ≤ Real.exp (-μ) * μ ^ m / (m.factorial : ℝ) := by
      have := le_of_lt (Set.mem_Ioi.1 hμ); positivity
    linarith

/-- Pointwise comparison of Poisson envelopes (more total mass, or failure mass relabelled as
kill mass, lowers the envelope). -/
theorem env_mono (n : ℕ) (x K L K' L' : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) (hLL : L ≤ L')
    (hT : K' + L' ≤ K + L) :
    Real.exp (-(x * K)) * ∑ k ∈ Finset.range n, Real.exp (-(x * L)) * (x * L) ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-(x * K')) *
          ∑ k ∈ Finset.range n, Real.exp (-(x * L')) * (x * L') ^ k / (k.factorial : ℝ) := by
  have h1 : ∀ (A B : ℝ), Real.exp (-(x * A)) *
      ∑ k ∈ Finset.range n, Real.exp (-(x * B)) * (x * B) ^ k / (k.factorial : ℝ) =
      Real.exp (-(x * (A + B))) * ∑ k ∈ Finset.range n, (x * B) ^ k / (k.factorial : ℝ) := by
    intro A B
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [show -(x * (A + B)) = -(x * A) + -(x * B) by ring, Real.exp_add]; ring
  rw [h1, h1]
  apply mul_le_mul
  · exact Real.exp_le_exp.2 (by nlinarith)
  · apply Finset.sum_le_sum; intro k _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hLL hx) k
  · exact Finset.sum_nonneg (fun k _ => by positivity)
  · exact (Real.exp_pos _).le

/-- Lowering both the kill mass and the failure mass raises the envelope. -/
theorem env_mono' (n : ℕ) (x K L K' L' : ℝ) (hx : 0 ≤ x) (hL' : 0 ≤ L') (hLL : L' ≤ L)
    (hKK : K' ≤ K) :
    Real.exp (-(x * K)) * ∑ k ∈ Finset.range n, Real.exp (-(x * L)) * (x * L) ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-(x * K')) *
          ∑ k ∈ Finset.range n, Real.exp (-(x * L')) * (x * L') ^ k / (k.factorial : ℝ) := by
  have hanti := pois_cdf_antitone n
  have h := hanti (Set.mem_Ici.2 (mul_nonneg hx hL')) (Set.mem_Ici.2 (mul_nonneg hx (hL'.trans hLL)))
    (mul_le_mul_of_nonneg_left hLL hx)
  simp only at h
  apply mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) h
  · exact Finset.sum_nonneg (fun k _ => by have := mul_nonneg hx (hL'.trans hLL); positivity)
  · exact (Real.exp_pos _).le

end OfflineStochMatch.Attenuation.OwnAux

namespace OfflineStochMatch.Attenuation.DynkinAux

lemma u_facts (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (p y : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ y * aT (p * y) ∧ y * aT (p * y) ≤ Real.exp (-(p / 2)) ∧
      y * aT (p * y) / (1 - p * (y * aT (p * y)) / 2) ≤ y := by
  have hz0 : 0 ≤ p * y := mul_nonneg hp0 hy0
  have hz1 : p * y ≤ 1 := by nlinarith
  have hfin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u * (1 + p * y / 2) ≤ y →
      u / (1 - p * u / 2) ≤ y := by
    intro u hu0 hu1 h
    have hd : 0 < 1 - p * u / 2 := by nlinarith
    rw [div_le_iff₀ hd]; nlinarith
  rcases haT with rfl | rfl
  · unfold expAtt
    set E := Real.exp (-(1 / 2 * (p * y)))
    have hE0 : 0 < E := Real.exp_pos _
    have hE : E * (1 + p * y / 2) ≤ 1 := by
      have h1 : 1 + p * y / 2 ≤ Real.exp (p * y / 2) := by
        have := Real.add_one_le_exp (p * y / 2); linarith
      have h2 : E * Real.exp (p * y / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      nlinarith
    have hexp : y * E ≤ Real.exp (-(p / 2)) := by
      have h1 : y ≤ Real.exp (-(p * (1 - y) / 2)) := by
        have := Real.add_one_le_exp (-(p * (1 - y) / 2)); nlinarith
      have h2 : Real.exp (-(p / 2)) = E * Real.exp (-(p * (1 - y) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2, mul_comm y]
      exact mul_le_mul_of_nonneg_left h1 hE0.le
    have hu1 : y * E ≤ 1 := hexp.trans (Real.exp_le_one_iff.2 (by linarith))
    refine ⟨mul_nonneg hy0 hE0.le, hexp, hfin _ (mul_nonneg hy0 hE0.le) hu1 ?_⟩
    nlinarith
  · unfold linAtt
    have hl : y * (1 - 1 / 2 * (p * y)) ≤ 1 - p / 2 := by nlinarith
    have he : 1 - p / 2 ≤ Real.exp (-(p / 2)) := by
      have := Real.add_one_le_exp (-(p / 2)); linarith
    refine ⟨mul_nonneg hy0 (by linarith), hl.trans he, hfin _ (mul_nonneg hy0 (by linarith))
      (by linarith) ?_⟩
    nlinarith [mul_nonneg (mul_nonneg hz0 hz0) hy0]

end OfflineStochMatch.Attenuation.DynkinAux

namespace OfflineStochMatch.Attenuation.DynkinAux
open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.OwnAux

theorem final {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (n : ℕ) (hn : 3 ≤ n) (htn : t r = n) (m F δ : ℝ)
    (hm : m = ∑ f ∈ otherIncident G e r, p f * y f)
    (hF : F = ∑ f ∈ otherIncident G e r, (1 - p f) * y f)
    (hδ : δ = max 0 (F - ((n : ℝ) - 1))) (hbud : m + δ ≤ 1) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(x * (m + δ))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * (F - δ))) * (x * (F - δ)) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..1, sideProb G p t y aT e r x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hnk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  rw [hnk] at hδ
  set D := otherIncident G e r with hD
  set u : E → ℝ := fun f => y f * attProb aT p y f with hu_def
  have huf : ∀ f, 0 ≤ u f ∧ u f ≤ Real.exp (-(p f / 2)) ∧ u f / (1 - p f * u f / 2) ≤ y f :=
    fun f => u_facts aT haT (p f) (y f) (hp f).1 (hp f).2 (hy f).1 (hy f).2
  have hu1 : ∀ f, u f ≤ 1 := fun f =>
    (huf f).2.1.trans (Real.exp_le_one_iff.2 (by linarith [(hp f).1]))
  have hkp0 : ∀ f, kp u p f 0 = u f / (1 - p f * u f / 2) := by
    intro f; unfold kp st; simp
  -- flow bounds
  have hflow : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ f, 0 ≤ st (u f) s ∧ st (u f) s ≤ u f ∧
      0 ≤ kp u p f s ∧ kp u p f s ≤ kp u p f 0 := by
    intro s hs f
    obtain ⟨-, h0, h1⟩ := st_bounds (u f) s (huf f).1 (hu1 f) hs.1 hs.2
    have := kap_mono (p f) (st (u f) s) (u f) (hp f).1 (hp f).2 h0 h1 (hu1 f)
    refine ⟨h0, h1, this.1, ?_⟩
    rw [hkp0]; exact this.2
  set R0 := ∑ f ∈ D, (1 - p f) * kp u p f 0 with hR0
  have hR0F : R0 ≤ F := by
    rw [hF]; apply Finset.sum_le_sum; intro f _
    rw [hkp0]; exact mul_le_mul_of_nonneg_left (huf f).2.2 (by linarith [(hp f).2])
  have hR00 : 0 ≤ R0 := Finset.sum_nonneg fun f _ =>
    mul_nonneg (by linarith [(hp f).2]) (hflow 0 ⟨le_rfl, one_pos⟩ f).2.2.1
  have hP0m : ∑ f ∈ D, p f * kp u p f 0 ≤ m := by
    rw [hm]; apply Finset.sum_le_sum; intro f _
    rw [hkp0]; exact mul_le_mul_of_nonneg_left (huf f).2.2 (hp f).1
  set c : ℝ := if R0 ≤ (k : ℝ) then 1 else (k : ℝ) / R0 with hc
  have hcfacts : 0 < c ∧ c ≤ 1 ∧ c * R0 ≤ k ∧ (1 - c) * R0 ≤ δ ∧ c * R0 ≤ F - δ := by
    by_cases h : R0 ≤ (k : ℝ)
    · rw [hc, if_pos h]
      refine ⟨one_pos, le_rfl, by linarith, by rw [hδ]; simp, ?_⟩
      rw [hδ]
      rcases le_total 0 (F - k) with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
    · push Not at h
      have hR : 0 < R0 := lt_of_le_of_lt (by linarith) h
      rw [hc, if_neg (not_le.2 h)]
      refine ⟨div_pos (by linarith) hR, (div_le_one hR).2 h.le, by field_simp; rfl, ?_, ?_⟩
      · rw [hδ, sub_mul, div_mul_cancel₀ _ hR.ne', one_mul]
        exact (by linarith : R0 - k ≤ F - k).trans (le_max_right _ _)
      · rw [div_mul_cancel₀ _ hR.ne', hδ, max_eq_right (by linarith)]; linarith
  obtain ⟨hc0, hc1, hcR, hcδ, hcF⟩ := hcfacts
  -- the local condition along the flow
  have hKT : ∀ s ∈ Set.Ico (0:ℝ) 1, 0 ≤ Kf u p D s ∧ 0 ≤ Th u p D c s ∧ Th u p D c s ≤ k := by
    intro s hs
    have hRs : ∑ f ∈ D, (1 - p f) * kp u p f s ≤ R0 := Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_left (hflow s hs f).2.2.2 (by linarith [(hp f).2])
    have hRs0 : 0 ≤ ∑ f ∈ D, (1 - p f) * kp u p f s := Finset.sum_nonneg fun f _ =>
      mul_nonneg (by linarith [(hp f).2]) (hflow s hs f).2.2.1
    refine ⟨Finset.sum_nonneg fun f _ => (hflow s hs f).2.2.1, mul_nonneg hc0.le hRs0, ?_⟩
    unfold Th
    calc c * ∑ f ∈ D, (1 - p f) * kp u p f s ≤ c * R0 := mul_le_mul_of_nonneg_left hRs hc0.le
      _ ≤ k := hcR
  have hLC : ∀ s ∈ Set.Ico (0:ℝ) 1, 0 ≤ LCs u p D c k s := by
    intro s hs
    have hRs : ∑ f ∈ D, (1 - p f) * kp u p f s ≤ R0 := Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_left (hflow s hs f).2.2.2 (by linarith [(hp f).2])
    have hPs : ∑ f ∈ D, p f * kp u p f s ≤ ∑ f ∈ D, p f * kp u p f 0 := Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_left (hflow s hs f).2.2.2 (hp f).1
    have hL := lc_three D (fun f => st (u f) s) p c (k + 1) hn (fun f _ => hp f)
      (fun f _ => ⟨(hflow s hs f).1, (hflow s hs f).2.1.trans (huf f).2.1⟩) hc0 hc1
      (Kf u p D s) (Th u p D c s) rfl rfl
      (by have := (hKT s hs).2.2; push_cast; linarith)
      (by
        have h1 : (1 - c) * ∑ f ∈ D, (1 - p f) * kp u p f s ≤ (1 - c) * R0 :=
          mul_le_mul_of_nonneg_left hRs (by linarith)
        show ∑ f ∈ D, p f * kp u p f s + (1 - c) * ∑ f ∈ D, (1 - p f) * kp u p f s ≤ 1
        linarith)
    simp only [Nat.add_sub_cancel] at hL
    rw [int_exp_en0, int_exp_en1, int_exp_en1] at hL
    unfold LCs Psi
    unfold Q
    exact hL
  have hH0 := Hf_zero_nonneg u p D c k (k : ℝ) (fun f _ => ⟨(huf f).1, hu1 f⟩) (fun f _ => hp f)
    hKT hLC
  unfold Hf at hH0
  simp only [sub_zero, one_mul, mul_zero, Finset.prod_const_one, mul_one] at hH0
  -- the side probability as Q
  have hside : ∫ x in (0:ℝ)..1, sideProb G p t y aT e r x =
      ∫ x in (0:ℝ)..1, Q (fun f => x * (u f * (1 - p f))) (fun f => 1 - x * u f) D (k + 1) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    rw [sideProb_eq_sum]
    unfold Q
    rw [htn]
    apply Finset.sum_congr
    · apply Finset.filter_congr
      intro F _
      constructor
      · intro h; have : ((F.card + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
        have := ENat.natCast_le_natCast.1 this; omega
      · intro h; have : F.card + 1 ≤ k + 1 := by omega
        exact_mod_cast this
    · intro F _
      congr 1
      · apply Finset.prod_congr rfl; intro f _; simp only [u]; ring
      · apply Finset.prod_congr rfl; intro f _; simp only [u]; ring
  rw [hside]
  -- Psi(0) dominates the target
  have hPsi0 : Psi u p D c k 0 = ∫ v in (0:ℝ)..1, Real.exp (-(v * Kf u p D 0)) *
      ∑ i ∈ Finset.range (k + 1), (v * Th u p D c 0) ^ i / (i.factorial : ℝ) := by
    rw [int_exp_en0]; rfl
  have hK0 : Kf u p D 0 - Th u p D c 0 ≤ m + δ := by
    have : Kf u p D 0 - Th u p D c 0 = ∑ f ∈ D, p f * kp u p f 0 + (1 - c) * R0 := by
      unfold Kf Th
      rw [show ∑ f ∈ D, kp u p f 0 = ∑ f ∈ D, (p f * kp u p f 0 + (1 - p f) * kp u p f 0) by
        apply Finset.sum_congr rfl; intro f _; ring, Finset.sum_add_distrib]
      ring
    rw [this]; linarith
  have hT0 : 0 ≤ Th u p D c 0 := (hKT 0 ⟨le_rfl, one_pos⟩).2.1
  have hTF : Th u p D c 0 ≤ F - δ := hcF
  have hmono : ∫ x in (0 : ℝ)..1, Real.exp (-(x * (m + δ))) *
        ∑ i ∈ Finset.range (k + 1),
          Real.exp (-(x * (F - δ))) * (x * (F - δ)) ^ i / (i.factorial : ℝ) ≤
      ∫ v in (0:ℝ)..1, Real.exp (-(v * Kf u p D 0)) *
        ∑ i ∈ Finset.range (k + 1), (v * Th u p D c 0) ^ i / (i.factorial : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-(x * (m + δ))) *
        ∑ i ∈ Finset.range (k + 1),
          Real.exp (-(x * (F - δ))) * (x * (F - δ)) ^ i / (i.factorial : ℝ)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun v : ℝ => Real.exp (-(v * Kf u p D 0)) *
        ∑ i ∈ Finset.range (k + 1), (v * Th u p D c 0) ^ i / (i.factorial : ℝ)).intervalIntegrable _ _
    intro x hx
    have h := env_mono' (k + 1) x (m + δ) (F - δ) (Kf u p D 0 - Th u p D c 0) (Th u p D c 0)
      hx.1 hT0 hTF hK0
    have hid : Real.exp (-(x * (Kf u p D 0 - Th u p D c 0))) *
        ∑ i ∈ Finset.range (k + 1), Real.exp (-(x * Th u p D c 0)) * (x * Th u p D c 0) ^ i /
          (i.factorial : ℝ) =
        Real.exp (-(x * Kf u p D 0)) *
          ∑ i ∈ Finset.range (k + 1), (x * Th u p D c 0) ^ i / (i.factorial : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [show -(x * Kf u p D 0) = -(x * (Kf u p D 0 - Th u p D c 0)) + -(x * Th u p D c 0) by ring,
        Real.exp_add]
      ring
    linarith
  rw [← hPsi0] at hmono
  linarith

end OfflineStochMatch.Attenuation.DynkinAux

open OfflineStochMatch.Attenuation in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (n : ℕ) (hn : 2 ≤ n) (htn : t r = n) (m F δ : ℝ)
    (hm : m = ∑ f ∈ otherIncident G e r, p f * y f)
    (hF : F = ∑ f ∈ otherIncident G e r, (1 - p f) * y f)
    (hδ : δ = max 0 (F - ((n : ℝ) - 1))) (hbud : m + δ ≤ 1) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(x * (m + δ))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * (F - δ))) * (x * (F - δ)) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..1, sideProb G p t y aT e r x := by
  rcases eq_or_lt_of_le hn with rfl|hge
  · norm_num only [Nat.cast_ofNat] at hδ
    have hF0 : 0 ≤ F := by
      rw [hF]
      exact Finset.sum_nonneg fun f _ => mul_nonneg (sub_nonneg.mpr (hp f).2) (hy f).1
    have hd : 0 ≤ δ := hδ.symm ▸ le_max_left _ _
    have hL : 0 ≤ F-δ := by
      rw [hδ]; exact sub_nonneg.mpr (max_le hF0 (by linarith))
    have hL1 : F-δ ≤ 1 := by
      rw [hδ]; linarith [le_max_right 0 (F-1)]
    have ht : ∑ i ∈ otherIncident G e r, y i ≤ m + δ + (F-δ) := by
      have he : m + F = ∑ i ∈ otherIncident G e r, y i := by
        rw [hm,hF,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      linarith
    have h := side_int_two (otherIncident G e r) p y hp hy aT haT (m+δ) (F-δ)
      hbud hL hL1 ht (by linarith)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_zero,
        Nat.factorial_one,pow_zero,pow_one,Nat.cast_one,div_one,zero_add,mul_one]
      rw [show -(x*(m+δ+(F-δ))) = -(x*(m+δ)) + -(x*(F-δ)) by ring,Real.exp_add]
      ring
    · apply intervalIntegral.integral_congr
      intro x _
      rw [sideProb_eq_sum,htn]
      unfold attProb
      apply Finset.sum_congr _ (fun _ _ => rfl)
      apply Finset.filter_congr
      intro A _
      constructor
      · intro hA
        exact_mod_cast (show A.card + 1 ≤ 2 by omega)
      · intro hA
        have : A.card + 1 ≤ 2 := by exact_mod_cast hA
        omega
  · exact OfflineStochMatch.Attenuation.DynkinAux.final G p y t aT hp hy haT e r n hge htn
      m F δ hm hF hδ hbud
