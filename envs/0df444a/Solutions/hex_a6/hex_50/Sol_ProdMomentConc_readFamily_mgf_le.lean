-- Prove2me | solution 1 for ProdMomentConc.readFamily_mgf_le
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T06:33:29.646755+00:00
-- url     : https://prove2.me/submissions/e0b3ed96-9d75-4ec8-978c-107cc3793ab6

import Mathlib

namespace ProdMomentConc.ReadDegreeReplay


section

open Finset

namespace ReadDegree

/-- A probability-weighted product-of-roots inequality for a single coordinate. -/
theorem weighted_roots {ι β : Type*} [Fintype ι] [Fintype β]
    (k : ℕ) (hk : 0 < k) (hc : Fintype.card ι ≤ k)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hw₁ : ∑ b, w b = 1)
    (f : ι → β → ℝ) (hf : ∀ i b, 0 ≤ f i b) :
    (∑ b, w b * ∏ i, f i b ^ (1 / (k : ℝ))) ≤
      ∏ i, (∑ b, w b * f i b) ^ (1 / (k : ℝ)) := by
  classical
  let r : ℝ := 1 / (k : ℝ)
  let A (i : ι) : ℝ := ∑ b, w b * f i b
  change (∑ b, w b * ∏ i, f i b ^ r) ≤ ∏ i, A i ^ r
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < r := one_div_pos.mpr hkr
  have hA i : 0 ≤ A i := Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (hf i b)
  by_cases hzero : ∃ i, A i = 0
  · obtain ⟨i, hi⟩ := hzero
    have hB (b : β) : w b * (∏ j, f j b ^ r) = 0 := by
      by_cases hb : w b = 0
      · simp [hb]
      · have hbi : w b * f i b ≤ A i :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hf i j)) (Finset.mem_univ b)
        have hfi : f i b = 0 := by
          rw [hi] at hbi
          exact le_antisymm (nonpos_of_mul_nonpos_right hbi (lt_of_le_of_ne (hw b) (Ne.symm hb))) (hf i b)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show f i b ^ r = 0 by
          rw [hfi, Real.zero_rpow hr.ne'])]
        exact mul_zero _
    simp_rw [hB]
    simp only [Finset.sum_const_zero]
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hA i) _
  · have hApos i : 0 < A i := lt_of_le_of_ne (hA i) (Ne.symm (fun h => hzero ⟨i,h⟩))
    let g (i : ι) (b : β) : ℝ := f i b / A i
    let a : Option ι → ℝ := fun j => j.elim (1 - (Fintype.card ι : ℝ) * r) (fun _ => r)
    let z (b : β) : Option ι → ℝ := fun j => j.elim 1 (fun i => g i b)
    have hcr : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hc
    have hrest : 0 ≤ 1 - (Fintype.card ι : ℝ) * r := by
      apply sub_nonneg.mpr
      calc
        (Fintype.card ι : ℝ) * r ≤ (k : ℝ) * r :=
          mul_le_mul_of_nonneg_right hcr hr.le
        _ = 1 := by dsimp [r]; field_simp
    have hstep (b : β) : (∏ i, g i b ^ r) ≤
        (1 - (Fintype.card ι : ℝ) * r) + ∑ i, r * g i b := by
      have hsum : ∑ j, a j = 1 := by
        rw [Fintype.sum_option]
        simp [a, Finset.sum_const]
      have hgeom := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Option ι)) a (z b)
        (fun j _ => by cases j with | none => exact hrest | some _ => exact hr.le) hsum
        (fun j _ => by cases j with | none => exact zero_le_one | some i => exact div_nonneg (hf i b) (hA i))
      rw [Fintype.prod_option, Fintype.sum_option] at hgeom
      simpa [a, z] using hgeom
    have hmoment (i : ι) : ∑ b, w b * g i b = 1 := by
      simp_rw [g, ← mul_div_assoc, ← Finset.sum_div]
      exact div_self (hApos i).ne'
    have havg : (∑ b, w b * (∑ i, r * g i b)) = (Fintype.card ι : ℝ) * r := by
      calc
        _ = ∑ i, ∑ b, w b * (r * g i b) := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ i, r * ∑ b, w b * g i b := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by simp [hmoment, Finset.sum_const]
    have hprod : (∑ b, w b * ∏ i, g i b ^ r) ≤ 1 := by
      calc
        _ ≤ ∑ b, w b * ((1 - (Fintype.card ι : ℝ) * r) + ∑ i, r * g i b) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep b) (hw b)
        _ = 1 := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul, havg]
          ring
    have hden : 0 < ∏ i, A i ^ r :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hApos i) _
    have hnorm : (∑ b, w b * ∏ i, f i b ^ r) / (∏ i, A i ^ r) ≤ 1 := by
      simpa only [g, Real.div_rpow (hf _ _) (hA _), Finset.prod_div_distrib,
        ← mul_div_assoc, ← Finset.sum_div] using hprod
    simpa only [one_mul] using (div_le_iff₀ hden).mp hnorm

end ReadDegree

end

section

open Finset

namespace ReadDegree

noncomputable def cubeMean {β : Type*} [Fintype β] {m : ℕ} (w : Fin m → β → ℝ)
    (f : (Fin m → β) → ℝ) : ℝ :=
  ∑ x, (∏ j, w j (x j)) * f x

theorem cube_mean_cons {β : Type*} [Fintype β] {m : ℕ} (w : Fin (m+1) → β → ℝ)
    (f : (Fin (m+1) → β) → ℝ) :
    cubeMean w f = cubeMean (fun j : Fin m => w j.succ)
      (fun x => ∑ b, w 0 b * f (Fin.cons b x)) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (m+1) => β)
  unfold cubeMean
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let y : Fin (m + 1) → β := Fin.cons b x
  change ((∏ j, w j (y j)) * f y) =
    (∏ j, w j.succ (x j)) * (w 0 b * f y)
  rw [Fin.prod_univ_succ]
  simp only [y, Fin.cons_zero, Fin.cons_succ]
  ring

theorem cube_mean_mono {β : Type*} [Fintype β] {m : ℕ} (w : Fin m → β → ℝ)
    (hw : ∀ j b, 0 ≤ w j b) {f g : (Fin m → β) → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeMean w f ≤ cubeMean w g :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (Finset.prod_nonneg fun j _ => hw j (x j))

/-- A finite product inequality under a coordinate-wise read bound. -/
theorem cube_roots {ι β : Type*} [Fintype ι] [Fintype β] {m : ℕ}
    (k : ℕ) (hk : 0 < k)
    (w : Fin m → β → ℝ) (hw : ∀ j b, 0 ≤ w j b) (hw₁ : ∀ j, ∑ b, w j b = 1)
    (P : Fin m → Finset ι) (hP : ∀ j, (P j).card ≤ k)
    (f : ι → (Fin m → β) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hdep : ∀ i x y, (∀ j, i ∈ P j → x j = y j) → f i x = f i y) :
    cubeMean w (fun x => ∏ i, f i x ^ (1 / (k : ℝ))) ≤
      ∏ i, (cubeMean w (f i)) ^ (1 / (k : ℝ)) := by
  classical
  induction m with
  | zero =>
    let x : Fin 0 → β := fun j => Fin.elim0 j
    have hbase (g : (Fin 0 → β) → ℝ) : cubeMean w g = g x := by
      unfold cubeMean
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        exact (hy (Subsingleton.elim _ _)).elim
      · exact fun hx => (hx (Finset.mem_univ x)).elim
    simp only [hbase, le_refl]
  | succ m ih =>
    let r : ℝ := 1 / (k : ℝ)
    let w' (j : Fin m) := w j.succ
    let G (i : ι) (x : Fin m → β) := ∑ b, w 0 b * f i (Fin.cons b x)
    have hG i x : 0 ≤ G i x := Finset.sum_nonneg fun b _ => mul_nonneg (hw 0 b) (hf i _)
    have hGdep (i : ι) (x y : Fin m → β)
        (hxy : ∀ j : Fin m, i ∈ P j.succ → x j = y j) : G i x = G i y := by
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      apply hdep
      intro j
      exact Fin.cases (by simp) (fun u hu => hxy u hu) j
    have hstep (x : Fin m → β) :
        (∑ b, w 0 b * ∏ i, f i (Fin.cons b x) ^ r) ≤ ∏ i, G i x ^ r := by
      let S := P 0
      let T := Finset.univ \ S
      let C := ∏ i ∈ T, G i x ^ r
      have hsplit (u : ι → ℝ) : ∏ i, u i = (∏ i ∈ T, u i) * ∏ i ∈ S, u i :=
        (Finset.prod_sdiff (Finset.subset_univ S)).symm
      have hconst (i : ι) (hi : i ∈ T) (b : β) : f i (Fin.cons b x) = G i x := by
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have heq (a : β) : f i (Fin.cons a x) = f i (Fin.cons b x) := by
          apply hdep
          intro j
          exact Fin.cases (fun h => (hnot h).elim) (fun j _ => rfl) j
        unfold G
        simp_rw [heq, ← Finset.sum_mul, hw₁, one_mul]
      have hprod (b : β) : (∏ i, f i (Fin.cons b x) ^ r) = C * ∏ i ∈ S, f i (Fin.cons b x) ^ r := by
        rw [hsplit]
        congr 1
        exact Finset.prod_congr rfl fun i hi => congrArg (fun z : ℝ => z ^ r) (hconst i hi b)
      have hc : Fintype.card ↥S ≤ k := by simpa using hP 0
      have hlocal := weighted_roots (ι := ↥S) k hk hc (w 0) (hw 0) (hw₁ 0)
        (fun i b => f i (Fin.cons b x)) (fun i b => hf i _)
      change (∑ b, w 0 b * ∏ i : ↥S, f i (Fin.cons b x) ^ r) ≤
        (∏ i : ↥S, G i x ^ r) at hlocal
      have hatt (b : β) : (∏ i : ↥S, f i (Fin.cons b x) ^ r) =
          ∏ i ∈ S, f i (Fin.cons b x) ^ r := by
        rw [Finset.univ_eq_attach S]
        exact Finset.prod_attach S (fun i => f i (Fin.cons b x) ^ r)
      have hGtt : (∏ i : ↥S, G i x ^ r) = ∏ i ∈ S, G i x ^ r := by
        rw [Finset.univ_eq_attach S]
        exact Finset.prod_attach S (fun i => G i x ^ r)
      simp_rw [hatt, hGtt] at hlocal
      calc
        _ = C * (∑ b, w 0 b * ∏ i ∈ S, f i (Fin.cons b x) ^ r) := by
          simp_rw [hprod, Finset.mul_sum, mul_left_comm (w 0 _)]
        _ ≤ C * ∏ i ∈ S, G i x ^ r :=
          mul_le_mul_of_nonneg_left hlocal (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hG i x) _)
        _ = _ := (hsplit (fun i => G i x ^ r)).symm
    change cubeMean w (fun x => ∏ i, f i x ^ r) ≤ ∏ i, (cubeMean w (f i)) ^ r
    rw [cube_mean_cons w (fun x => ∏ i, f i x ^ r)]
    have hmeans (i : ι) : cubeMean w (f i) = cubeMean w' (G i) := cube_mean_cons w (f i)
    simp_rw [hmeans]
    exact (cube_mean_mono w' (fun j => hw j.succ) hstep).trans
      (ih w' (fun j => hw j.succ) (fun j => hw₁ j.succ) (fun j => P j.succ)
        (fun j => hP j.succ) G hG hGdep)

end ReadDegree

end

section

open Finset MeasureTheory ProbabilityTheory

namespace ReadDegree

theorem integral_eq_cube_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (X : Fin m → Ω → Bool)
    (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (g : (Fin m → Bool) → ℝ) :
    (∫ ω, g (fun j => X j ω) ∂μ) =
      cubeMean (fun j b => (μ.map (X j)).real {b}) g := by
  let Y (ω : Ω) (j : Fin m) := X j ω
  have hY : Measurable Y := measurable_pi_iff.mpr hXm
  have hg : Measurable g := Measurable.of_discrete
  let ν (j : Fin m) := μ.map (X j)
  have hν (j : Fin m) : IsProbabilityMeasure (ν j) :=
    Measure.isProbabilityMeasure_map (hXm j).aemeasurable
  have hmap : μ.map Y = Measure.pi ν :=
    hX.map_fun_eq_pi_map (fun j => (hXm j).aemeasurable)
  change (∫ ω, g (Y ω) ∂μ) = cubeMean (fun j b => (ν j).real {b}) g
  rw [← integral_map hY.aemeasurable hg.aestronglyMeasurable, hmap,
    integral_fintype Integrable.of_finite, cubeMean]
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]

theorem prod_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (r : ℝ) :
    (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Real.mul_rpow (ha i) (Finset.prod_nonneg fun j _ => ha j), ih]

end ReadDegree

/-- The read-degree product moment bound on independent Boolean coordinates. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (P : Fin n → Finset (Fin m)) (F : (i : Fin n) → (P i → Bool) → ℝ)
    (hF : ∀ i b, 0 ≤ F i b) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ Δ) :
    ∫ ω, ∏ i, F i (fun j => X j ω) ∂μ ≤
      (∏ i, ∫ ω, F i (fun j => X j ω) ^ Δ ∂μ) ^ (1 / (Δ : ℝ)) := by
  classical
  let w (j : Fin m) (b : Bool) := (μ.map (X j)).real {b}
  let f (i : Fin n) (x : Fin m → Bool) := F i (fun j => x j)
  let S (j : Fin m) : Finset (Fin n) := Finset.univ.filter (fun i => j ∈ P i)
  let r : ℝ := 1 / (Δ : ℝ)
  have hw (j : Fin m) (b : Bool) : 0 ≤ w j b := ENNReal.toReal_nonneg
  have hw₁ (j : Fin m) : ∑ b, w j b = 1 := by
    have hν : IsProbabilityMeasure (μ.map (X j)) :=
      Measure.isProbabilityMeasure_map (hXm j).aemeasurable
    change ∑ b : Bool, (μ.map (X j)).real {b} = 1
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hS (j : Fin m) : (S j).card ≤ Δ := by
    unfold S
    exact hread j
  have hdep (i : Fin n) (x y : Fin m → Bool)
      (hxy : ∀ j, i ∈ S j → x j = y j) : f i x ^ Δ = f i y ^ Δ := by
    have heq : (fun j : P i => x j) = (fun j : P i => y j) := by
      funext j
      exact hxy j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
    simp only [f, heq]
  have hf (i : Fin n) (x : Fin m → Bool) : 0 ≤ f i x := hF i _
  have hr (i : Fin n) (x : Fin m → Bool) : (f i x ^ Δ) ^ r = f i x := by
    rw [← Real.rpow_natCast_mul (hf i x)]
    have hpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    rw [show (Δ : ℝ) * r = 1 by dsimp [r]; field_simp, Real.rpow_one]
  have hmean (i : Fin n) : 0 ≤ ReadDegree.cubeMean w (fun x => f i x ^ Δ) :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hw j (x j)) (pow_nonneg (hf i x) _)
  have hbound := ReadDegree.cube_roots Δ hΔ w hw hw₁ S hS (fun i x => f i x ^ Δ)
    (fun i x => pow_nonneg (hf i x) _) hdep
  change ReadDegree.cubeMean w (fun x => ∏ i, (f i x ^ Δ) ^ r) ≤
    ∏ i, (ReadDegree.cubeMean w (fun x => f i x ^ Δ)) ^ r at hbound
  simp_rw [hr] at hbound
  change (∫ ω, ∏ i, f i (fun j => X j ω) ∂μ) ≤
    (∏ i, ∫ ω, f i (fun j => X j ω) ^ Δ ∂μ) ^ r
  rw [ReadDegree.integral_eq_cube_mean μ X hXm hX (fun x => ∏ i, f i x)]
  have hrewrite (i : Fin n) : (∫ ω, f i (fun j => X j ω) ^ Δ ∂μ) =
    ReadDegree.cubeMean w (fun x => f i x ^ Δ) :=
    ReadDegree.integral_eq_cube_mean μ X hXm hX (fun x => f i x ^ Δ)
  simp_rw [hrewrite]
  rw [ReadDegree.prod_rpow Finset.univ _ hmean]
  exact hbound

end

end ProdMomentConc.ReadDegreeReplay

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m k : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (P : Fin k → Finset (Fin m)) (f : (i : Fin k) → (P i → Bool) → ℝ)
    (hf : ∀ i b, 0 ≤ f i b ∧ f i b ≤ 1) (p : ℝ)
    (hmean : ∀ i, ∫ ω, f i (fun j => X j ω) ∂μ = p)
    (d : ℕ) (hd : 1 ≤ d) (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ d)
    (t : ℝ) (ht : 0 < t) :
    ∫ ω, Real.exp (t * ∑ i, f i (fun j => X j ω)) ∂μ ≤
        (∏ i, ∫ ω, Real.exp (t * (d : ℝ) * f i (fun j => X j ω)) ∂μ) ^ (1 / (d : ℝ)) ∧
      (∏ i, ∫ ω, Real.exp (t * (d : ℝ) * f i (fun j => X j ω)) ∂μ) ^ (1 / (d : ℝ)) ≤
        (1 - p + p * Real.exp (t * (d : ℝ))) ^ ((k : ℝ) / (d : ℝ)) := by
  classical
  let Y (i : Fin k) (ω : Ω) : ℝ := f i (fun j => X j ω)
  let c : ℝ := t * (d : ℝ)
  have dn : (0 : ℝ) < d := by exact_mod_cast hd
  have cn : 0 ≤ c := mul_nonneg ht.le dn.le
  change (∫ ω, Real.exp (t * ∑ i, Y i ω) ∂μ) ≤
      (∏ i, ∫ ω, Real.exp (c * Y i ω) ∂μ) ^ (1 / (d : ℝ)) ∧
    (∏ i, ∫ ω, Real.exp (c * Y i ω) ∂μ) ^ (1 / (d : ℝ)) ≤
      (1-p+p*Real.exp c) ^ ((k : ℝ) / (d : ℝ))
  constructor
  · have h := ProdMomentConc.ReadDegreeReplay.solution μ X hXm hX P
      (fun i b => Real.exp (t * f i b)) (fun _ _ => Real.exp_nonneg _) d hd hread
    change (∫ ω, ∏ i, Real.exp (t * Y i ω) ∂μ) ≤
      (∏ i, ∫ ω, (Real.exp (t * Y i ω)) ^ d ∂μ) ^ (1 / (d : ℝ)) at h
    have left (ω : Ω) : (∏ i, Real.exp (t * Y i ω)) =
        Real.exp (t * ∑ i, Y i ω) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    have right (i : Fin k) (ω : Ω) :
        (Real.exp (t * Y i ω)) ^ d = Real.exp (c * Y i ω) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [c]
      ring
    simp_rw [left,right] at h
    exact h
  · by_cases k0 : k = 0
    · subst k
      simp
    have Ymeas (i : Fin k) : Measurable (Y i) :=
      (Measurable.of_discrete : Measurable (f i)).comp (measurable_pi_iff.mpr fun j => hXm j)
    have intY (i : Fin k) : Integrable (Y i) μ :=
      (integrable_const (1 : ℝ)).mono' (Ymeas i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf i _).1]
          exact (hf i _).2)
    have intExp (i : Fin k) : Integrable (fun ω => Real.exp (c * Y i ω)) μ :=
      (integrable_const (Real.exp c)).mono'
        (Real.measurable_exp.comp (measurable_const.mul (Ymeas i))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          apply Real.exp_le_exp.mpr
          simpa using mul_le_mul_of_nonneg_left (hf i _).2 cn)
    let A (i : Fin k) : ℝ := ∫ ω, Real.exp (c * Y i ω) ∂μ
    let B : ℝ := 1 - p + p * Real.exp c
    have nonneg (i : Fin k) : 0 ≤ A i :=
      integral_nonneg fun _ => Real.exp_nonneg _
    have bounded (i : Fin k) : A i ≤ B := by
      have subInt : Integrable (fun ω => 1 - Y i ω) μ := (integrable_const (1 : ℝ)).sub (intY i)
      have mulInt : Integrable (fun ω => Y i ω * Real.exp c) μ := (intY i).mul_const _
      calc
        A i ≤ ∫ ω, (1 - Y i ω) + Y i ω * Real.exp c ∂μ := by
          apply integral_mono (intExp i) (subInt.add mulInt)
          intro ω
          obtain ⟨_,convex⟩ := (show ConvexOn ℝ (Set.univ : Set ℝ) Real.exp from convexOn_exp)
          have h := @convex (0 : ℝ) (Set.mem_univ _) c (Set.mem_univ _) (1-Y i ω) (Y i ω)
            (sub_nonneg.mpr (hf i _).2) (hf i _).1 (by ring)
          simpa [smul_eq_mul, mul_comm (Y i ω) c] using h
        _ = B := by
          rw [integral_add subInt mulInt, integral_sub (integrable_const (1 : ℝ)) (intY i),
            integral_mul_const]
          have h : (∫ ω, Y i ω ∂μ) = p := hmean i
          simp [h,B]
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero k0⟩
    have b0 : 0 ≤ B := (nonneg i).trans (bounded i)
    have hp : (∏ i, A i) ≤ B ^ k := by
      calc
        (∏ i, A i) ≤ ∏ _i : Fin k, B :=
          Finset.prod_le_prod (fun i _ => nonneg i) (fun i _ => bounded i)
        _ = B ^ k := by simp
    calc
      (∏ i, A i) ^ (1 / (d : ℝ)) ≤ (B ^ k) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => nonneg i) hp
          (div_nonneg zero_le_one dn.le)
      _ = B ^ ((k : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast_mul b0, one_div, div_eq_mul_inv]
