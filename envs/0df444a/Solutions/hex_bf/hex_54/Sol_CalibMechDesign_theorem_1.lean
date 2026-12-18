-- Prove2me | solution 1 for CalibMechDesign.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:05:12.90407+00:00
-- url     : https://prove2.me/submissions/458c4e57-aa73-4404-bdd1-60db3fc15bf5

import Theorems.hex_20.hex_ae.Thm_CalibMechDesign_existsPhiFull
import Theorems.hex_2c.hex_65.Thm_CalibMechDesign_existsPosteriorMap
import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent

open CalibMechDesign Finset

private theorem privateSignal {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (hpv : PrivateValues M)
    (ω : Ω) (d : (∀ i, Θ i) → (∀ i, A i) → ℝ) (hd : CKICIR M ω d)
    (i : ι) (μ : Belief Ω) :
    ICAtI M i μ.val (interim M ω d i) ∧ IRAtI M i μ.val (interim M ω d i) := by
  constructor
  · intro t r
    apply Finset.sum_le_sum
    intro x _
    simp_rw [hpv i _ t x ω]
    exact mul_le_mul_of_nonneg_left (hd.2 i t r).1 (mul_nonneg (μ.property.1 x) ((M.f_mem i x).1 t))
  · intro t
    apply Finset.sum_le_sum
    intro x _
    simp_rw [hpv i _ t x ω]
    exact mul_le_mul_of_nonneg_left (hd.2 i t t).2 (mul_nonneg (μ.property.1 x) ((M.f_mem i x).1 t))

open MeasureTheory

private theorem fullCalibrated {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) (hpv : PrivateValues M)
    (φ : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ) (hf : IsPhiFull M w φ) :
    CalibICIRN M φ := by
  classical
  intro i
  have hm (ω) : Measurable (calibSignalN M φ i ω) := by
    apply measurable_pi_lambda; intro t
    apply measurable_pi_lambda; intro b
    unfold calibSignalN interim
    repeat first | apply Finset.measurable_sum; intro _ _ | apply Measurable.mul | apply measurable_const | split_ifs | apply hf.1.2
  obtain ⟨T,hT⟩ := existsPosteriorMap M.μ0 M.μ0_mem _ hm
  refine ⟨T,hT,fun ω _ => Filter.Eventually.of_forall fun ε => ?_⟩
  exact privateSignal M hpv ω _ (hf.2 ω ε).1 i _

open scoped ENNReal

private theorem posteriorPositive {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (p : Ω → ℝ) (π : Ω → unitInterval → X) (T : X → Belief Ω)
    (h : IsPosteriorMap p π T) (ω : Ω) (hω : 0 < p ω) :
    ∀ᵐ ε ∂(volume : Measure unitInterval), 0 < (T (π ω ε)).val ω := by
  let B := {x : X | (T x).val ω = 0}
  have hm : Measurable (fun x => (T x).val ω) :=
    (measurable_pi_apply ω).comp (measurable_subtype_coe.comp h.1)
  have hB : MeasurableSet B := measurableSet_eq_fun hm measurable_const
  have hz := h.2 ω B hB
  have hzero : (∫⁻ x in B, ENNReal.ofReal ((T x).val ω) ∂(signalDist p π)) = 0 := by
    apply (lintegral_congr_ae _).trans (lintegral_zero)
    filter_upwards [ae_restrict_mem hB] with x hx
    simp [show (T x).val ω = 0 from hx]
  have hz' := mul_eq_zero.mp (hz.trans hzero)
  have hn := hz'.resolve_left (ENNReal.ofReal_pos.mpr hω).ne'
  have ha : ∀ᵐ ε ∂(volume : Measure unitInterval), ε ∉ π ω ⁻¹' B := by
    rw [ae_iff]
    simp only [not_not]
    exact hn
  filter_upwards [ha] with ε hε
  exact lt_of_le_of_ne ((T (π ω ε)).property.1 ω) (Ne.symm hε)


private theorem productMarginal {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (g : (i : ι) → A i → ℝ) (hg : ∀ i, g i ∈ stdSimplex ℝ (A i)) :
    (fun a : (∀ i,A i) => ∏ i, g i (a i)) ∈ stdSimplex ℝ (∀ i,A i) ∧
    ∀ i (v : A i), (∑ a : (∀ j,A j), if a i = v then ∏ j, g j (a j) else 0) = g i v := by
  classical
  have dist (k : (i : ι) → A i → ℝ) : (∑ a : (∀ j,A j), ∏ j, k j (a j)) = ∏ j, ∑ x, k j x := by
    simpa using (prod_univ_sum (fun j => (univ : Finset (A j))) k).symm
  refine ⟨⟨fun a => prod_nonneg fun j _ => (hg j).1 _, ?_⟩,?_⟩
  · simp [dist, fun j => (hg j).2]
  intro i v
  let k (j : ι) (x : A j) : ℝ :=
    if h : j = i then (if h ▸ x = v then g j x else 0) else g j x
  have heq (a : ∀ j,A j) : (if a i = v then ∏ j, g j (a j) else 0) = ∏ j, k j (a j) := by
    rw [← mul_prod_erase univ (fun j => k j (a j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => g j (a j)) (mem_univ i)]
    have he : ∏ j ∈ univ.erase i, k j (a j) = ∏ j ∈ univ.erase i, g j (a j) :=
      prod_congr rfl fun j hj => by simp [k,(mem_erase.mp hj).1]
    rw [he]; by_cases h : a i = v <;> simp [h,k]
  simp_rw [heq]
  rw [dist, ← mul_prod_erase univ _ (mem_univ i)]
  have hone : ∏ j ∈ univ.erase i, ∑ x, k j x = 1 := prod_eq_one fun j hj => by
    simpa [k,(mem_erase.mp hj).1] using (hg j).2
  rw [hone]; simp [k]

private theorem completeRows {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (ω : Ω) (d : (∀ j, Θ j) → (∀ j, A j) → ℝ)
    (hd : ∀ θ, d θ ∈ stdSimplex ℝ (∀ j, A j))
    (hs : ∀ i (t : Θ i), 0 < M.f i ω t → ∀ r : Θ i,
      (∑ a, interim M ω d i r a * M.u i a t ω ≤ ∑ a, interim M ω d i t a * M.u i a t ω) ∧
      M.u i (M.a0 i) t ω ≤ ∑ a, interim M ω d i t a * M.u i a t ω) :
    ∃ d', CKICIR M ω d' ∧ ∀ θ, (∀ j, 0 < M.f j ω (θ j)) → d' θ = d θ := by
  classical
  have marginal (i : ι) (ω : Ω) (t : Θ i) :
      ∑ θ : (∀ j, Θ j), (if θ i = t then othersProb M i ω θ else 0) = 1 := by
    let g (j : ι) (v : Θ j) : ℝ := if h : j = i then (if h ▸ v = t then 1 else 0) else M.f j ω v
    have prod_eq (θ : ∀ j, Θ j) : ∏ j, g j (θ j) = if θ i = t then othersProb M i ω θ else 0 := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      have hrest : ∏ j ∈ univ.erase i, g j (θ j) = othersProb M i ω θ := by
        apply prod_congr rfl
        intro j hj
        simp [g, (mem_erase.mp hj).1]
      rw [hrest]
      split_ifs <;> simp_all [g]
    simp_rw [← prod_eq]
    have hsum (j) : ∑ v, g j v = 1 := by
      by_cases hj : j = i
      · subst j; simp [g]
      · simpa [g,hj] using (M.f_mem j ω).2
    simpa [hsum] using (prod_univ_sum (fun j => (univ : Finset (Θ j))) g).symm

  let R (i : ι) (r : Option (Θ i)) : A i → ℝ := match r with
    | none => fun a => if a = M.a0 i then 1 else 0
    | some t => interim M ω d i t
  have hR (i) (r) : R i r ∈ stdSimplex ℝ (A i) := by
    cases r with
    | none => exact ⟨fun a => by dsimp [R]; positivity, by simp [R]⟩
    | some t =>
      change interim M ω d i t ∈ _
      constructor
      · intro a
        unfold interim othersProb
        apply sum_nonneg; intro θ _
        split_ifs
        · apply mul_nonneg (prod_nonneg fun j _ => (M.f_mem j ω).1 _)
          apply sum_nonneg; intro b _
          split_ifs <;> first | exact (hd θ).1 _ | rfl
        · rfl
      · change (∑ a, interim M ω d i t a) = 1
        unfold interim
        rw [sum_comm]
        convert marginal i ω t using 1
        apply sum_congr rfl; intro θ _
        split_ifs with h
        · simp only [← mul_sum]
          rw [sum_comm]
          simp [(hd θ).2]
        · simp
  let U (i : ι) (t : Θ i) (r : Option (Θ i)) := ∑ a, R i r a * M.u i a t ω
  have hmax (i : ι) (t : Θ i) : ∃ r, ∀ r', U i t r' ≤ U i t r := by
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image univ (U i t) univ_nonempty
    exact ⟨r,fun r' => hr r' (mem_univ _)⟩
  choose best hbest using hmax
  let choice (i : ι) (t : Θ i) := if 0 < M.f i ω t then some t else best i t
  have hchoice (i) (t : Θ i) (r) : U i t r ≤ U i t (choice i t) := by
    dsimp [choice]
    split_ifs with h
    · cases r with
      | some b => exact (hs i t h b).1
      | none => simpa [U,R,ite_mul] using (hs i t h t).2
    · exact hbest i t r
  let d' (θ : ∀ j, Θ j) (a : ∀ j,A j) := if ∀ j, 0 < M.f j ω (θ j) then d θ a
    else ∏ j, R j (choice j (θ j)) (a j)
  have same (θ) (h : ∀ j, 0 < M.f j ω (θ j)) : d' θ = d θ := by funext a; simp [d',h]
  have hrow (i : ι) (t : Θ i) : interim M ω d' i t = R i (choice i t) := by
    funext a
    by_cases ht : 0 < M.f i ω t
    · change _ = R i (if 0 < M.f i ω t then some t else _) a
      rw [if_pos ht]
      change interim M ω d' i t a = interim M ω d i t a
      apply sum_congr rfl; intro θ _
      split_ifs with he
      · by_cases hθ : ∀ j, 0 < M.f j ω (θ j)
        · rw [same θ hθ]
        · obtain ⟨j,hj⟩ := Classical.not_forall.mp hθ
          have hji : j ≠ i := by rintro rfl; exact hj (he.symm ▸ ht)
          have hz : othersProb M i ω θ = 0 := prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ _⟩)
            (le_antisymm (le_of_not_gt hj) ((M.f_mem j ω).1 _))
          simp [hz]
      · rfl
    · change (∑ θ : (∀ j, Θ j), if θ i = t then othersProb M i ω θ *
            (∑ b : (∀ j, A j), if b i = a then d' θ b else 0) else 0) = _
      calc
        _ = ∑ θ : (∀ j, Θ j), (if θ i = t then othersProb M i ω θ else 0) * R i (choice i t) a := by
          apply sum_congr rfl; intro θ _
          split_ifs with he
          · have hn : ¬ ∀ j, 0 < M.f j ω (θ j) := fun h => ht (he ▸ h i)
            simp only [d', if_neg hn]
            rw [(productMarginal (fun j => R j (choice j (θ j))) (fun j => hR _ _)).2 i a, he]
          · simp
        _ = _ := by rw [← sum_mul, marginal, one_mul]
  refine ⟨d',⟨?_,?_⟩,same⟩
  · intro θ
    by_cases h : ∀ j, 0 < M.f j ω (θ j)
    · simpa [same θ h] using hd θ
    · simpa [d',h] using (productMarginal (fun j => R j (choice j (θ j))) (fun j => hR _ _)).1
  · intro i t r
    simp_rw [hrow]
    exact ⟨hchoice i t _, by simpa [U,R,ite_mul] using hchoice i t none⟩


theorem solution {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) (hpv : PrivateValues M) :
    (∃ φfull, IsPhiFull M w φfull) ∧
      ∀ φfull, IsPhiFull M w φfull → CalibICIRN M φfull ∧
        ∀ φ, IsMechanismN φ → CalibICIRN M φ → calibValueN M w φ ≤ calibValueN M w φfull := by
  classical
  refine ⟨existsPhiFull M w, fun F hF => ⟨fullCalibrated M w hpv F hF, ?_⟩⟩
  intro φ hm hc
  choose T hT hsignal using hc
  have hbound (ω : Ω) (hp : 0 < M.μ0 ω) : ∀ᵐ ε ∂(volume : Measure unitInterval),
      ckValue M w ω (fun θ a => φ θ ω ε a) ≤ ckValue M w ω (fun θ a => F θ ω ε a) := by
    have hi (i : ι) := (hsignal i ω hp).and (posteriorPositive _ _ _ (hT i) ω hp)
    filter_upwards [ae_all_iff.mpr hi] with ε hε
    let d := fun θ a => φ θ ω ε a
    have constraints (i : ι) (t : Θ i) (ht : 0 < M.f i ω t) (r : Θ i) :
        (∑ a, interim M ω d i r a * M.u i a t ω ≤ ∑ a, interim M ω d i t a * M.u i a t ω) ∧
        M.u i (M.a0 i) t ω ≤ ∑ a, interim M ω d i t a * M.u i a t ω := by
      let μ := T i (calibSignalN M φ i ω ε)
      have hpos : 0 < ∑ x, μ.val x * M.f i x t := Finset.sum_pos' (fun x _ =>
        mul_nonneg (μ.property.1 _) ((M.f_mem i x).1 _)) ⟨ω,mem_univ _,mul_pos (hε i).2 ht⟩
      obtain ⟨hic,hir⟩ := (hε i).1
      have ha := hic t r
      have hb := hir t
      simp_rw [fun a x => hpv i a t x ω, ← sum_mul] at ha hb
      exact ⟨le_of_mul_le_mul_left ha hpos, le_of_mul_le_mul_left hb hpos⟩
    obtain ⟨d',hd',hsame⟩ := completeRows M ω d (fun θ => hm.1 θ ω ε) constraints
    apply le_trans _ ((hF.2 ω ε).2 d' hd')
    apply le_of_eq
    unfold ckValue
    apply sum_congr rfl; intro θ _
    by_cases h : ∀ i, 0 < M.f i ω (θ i)
    · rw [hsame θ h]
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      have hz : typeProb M ω θ = 0 := prod_eq_zero (mem_univ i)
        (le_antisymm (le_of_not_gt hi) ((M.f_mem i ω).1 _))
      simp [hz]
  have hconvert (φ' : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ)
      (h : IsMechanismN φ') (ω : Ω) :
      (∑ θ, typeProb M ω θ * ∫ ε, ∑ a, φ' θ ω ε a * w a θ ω) =
      ∫ ε, ckValue M w ω (fun θ a => φ' θ ω ε a) := by
    have hi (θ a) : Integrable (fun ε => φ' θ ω ε a) := by
      apply Integrable.of_bound (h.2 θ ω a).aestronglyMeasurable 1
      filter_upwards with ε
      rw [Real.norm_eq_abs, abs_of_nonneg ((h.1 θ ω ε).1 a)]
      exact (stdSimplex_subset_Icc ℝ (h.1 θ ω ε)).2 a
    have hθ (θ) : Integrable (fun ε => ∑ a, φ' θ ω ε a * w a θ ω) :=
      integrable_finsetSum _ fun a _ => (hi θ a).mul_const _
    simp only [ckValue, integral_finsetSum _ (fun θ _ => (hθ θ).const_mul (typeProb M ω θ)), integral_const_mul]
  have hint (φ' : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ)
      (h : IsMechanismN φ') (ω : Ω) : Integrable (fun ε => ckValue M w ω (fun θ a => φ' θ ω ε a)) := by
    apply integrable_finsetSum; intro θ _
    apply Integrable.const_mul
    apply integrable_finsetSum; intro a _
    apply Integrable.mul_const
    apply Integrable.of_bound (h.2 θ ω a).aestronglyMeasurable 1
    filter_upwards with ε
    rw [Real.norm_eq_abs, abs_of_nonneg ((h.1 θ ω ε).1 a)]
    exact (stdSimplex_subset_Icc ℝ (h.1 θ ω ε)).2 a
  apply sum_le_sum; intro ω _
  by_cases hp : 0 < M.μ0 ω
  · rw [hconvert _ hm, hconvert _ hF.1]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae (hint _ hm _) (hint _ hF.1 _) (hbound ω hp)) hp.le
  · simp [le_antisymm (le_of_not_gt hp) (M.μ0_mem.1 ω)]
