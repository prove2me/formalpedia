-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:35.227021+00:00
-- url     : https://prove2.me/submissions/60581bae-630f-438e-adb2-139959338638

import Mathlib
import Definitions.hex_49.hex_ba.Def_SingleSampleCombPI_XOS_Supplement_GreedyDR

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open MeasureTheory

private lemma dom01 {A : Regime} {x : ℝ} (hx : x ∈ A.dom) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | divisible => exact hx

private lemma oneDom (A : Regime) : (1:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]

private lemma splitDom {A : Regime} {c x : ℝ} (hc : c ∈ A.dom) (hx : x ∈ A.dom) :
    min c x ∈ A.dom ∧ c - min c x ∈ A.dom := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num [Regime.dom]
  | divisible =>
    have h := le_min (dom01 hc).1 (dom01 hx).1
    exact ⟨⟨h, (min_le_left _ _).trans (dom01 hc).2⟩,
      ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ h).trans (dom01 hc).2⟩⟩

private lemma pack {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hx : ∀ i, x i ∈ A.dom)
    (s : Finset (Fin n)) (c : ℝ) (hc : c ∈ A.dom) :
    ∃ y : Fin n → ℝ, (∀ i ∈ s, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i ∈ s, y i) ≤ c ∧
      ∀ w : ℝ, (∑ i ∈ s, y i * (if w ≤ p i then 1 else 0)) =
        min c (∑ i ∈ s, x i * (if w ≤ p i then 1 else 0)) := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s p hs
      obtain ⟨hm, hr⟩ := splitDom hc (hx i)
      obtain ⟨z, hz, hsum, heq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) _ hr
      let y := Function.update z i (min c (x i))
      have same (k) (hk : k ∈ s.erase i) : y k = z k :=
        Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      have yi : y i = min c (x i) := Function.update_self _ _ _
      refine ⟨y, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h : k = i
        · subst k; rw [yi]; exact ⟨hm, min_le_right _ _⟩
        · have t := Finset.mem_erase.mpr ⟨h, hk⟩
          rw [same k t]; exact hz k t
      · rw [← Finset.sum_erase_add _ _ hi, yi, Finset.sum_congr rfl same]
        exact le_sub_iff_add_le.mp hsum
      · intro w
        rw [← Finset.sum_erase_add _ (fun k => y k * (if w ≤ p k then 1 else 0)) hi,
          ← Finset.sum_erase_add _ (fun k => x k * (if w ≤ p k then 1 else 0)) hi,
          Finset.sum_congr rfl (show ∀ k ∈ s.erase i, y k * (if w ≤ p k then 1 else 0) =
            z k * (if w ≤ p k then 1 else 0) from fun k hk => by rw [same k hk]), heq, yi]
        let R := ∑ k ∈ s.erase i, x k * (if w ≤ p k then 1 else 0)
        change min (c - min c (x i)) R + _ = min c (R + _)
        split_ifs with h
        · have hn : 0 ≤ R := Finset.sum_nonneg fun k _ =>
            mul_nonneg (dom01 (hx k)).1 (by split <;> norm_num)
          simp only [mul_one, min_def]
          split_ifs <;> linarith
        · have hz' : R = 0 := Finset.sum_eq_zero fun k hk => by
            rw [if_neg (mt (fun h' => h'.trans (hmax k (Finset.mem_of_mem_erase hk))) h), mul_zero]
          simp [hz', min_eq_right (dom01 hc).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, by simp, by simpa using (dom01 hc).1, by simp [min_eq_right (dom01 hc).1]⟩

private noncomputable def mass {n : ℕ} (p x : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑ i, x i * (if w ≤ p i then 1 else 0)

private lemma linearCake {n : ℕ} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IntegrableOn (mass p x) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0:ℝ), mass p x w) = ∑ i, p i * x i := by
  let f := fun i => (Set.Iic (p i)).indicator (fun _ => x i)
  have hf : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Set.Ioi (0:ℝ)) := by
    intro i _
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  have eq : mass p x = fun w => ∑ i, f i w := by
    funext w
    simp [mass, f, Set.indicator, mul_ite]
  rw [eq]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left (hp i), smul_eq_mul]

private noncomputable def cake {n : ℕ} (p x : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0:ℝ), min c (mass p x w)

private lemma best {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, x i ∈ A.dom) (c : ℝ) (hc : c ∈ A.dom) :
    IntegrableOn (fun w => min c (mass p x w)) (Set.Ioi 0) ∧
    (∃ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i, y i) ≤ c ∧
      cake p x c = ∑ i, p i * y i) ∧
    ∀ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) → (∑ i, y i) ≤ c →
      (∑ i, p i * y i) ≤ cake p x c := by
  obtain ⟨y, hy, hs, heq⟩ := pack p x hx Finset.univ c hc
  have h : (fun w => min c (mass p x w)) = mass p y := (funext heq).symm
  unfold cake
  rw [h]
  refine ⟨(linearCake p y hp).1, ⟨y, fun i => hy i (Finset.mem_univ _), hs,
    (linearCake p y hp).2⟩, ?_⟩
  intro z hz ht
  rw [← (linearCake p z hp).2]
  refine integral_mono (linearCake p z hp).1 (linearCake p y hp).1 ?_
  intro w
  rw [← h]
  apply le_min
  · apply le_trans _ ht
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (dom01 (hz i).1).1 (by split <;> norm_num)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i).2 (by split <;> norm_num)

private lemma fdCake {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hp : ∀ i j, 0 ≤ (b i).q (x i) j) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, cake (fun i => (b i).q (x i) j) (fun i => x i j) 1 := by
  let p := fun j i => (b i).q (x i) j
  let a := fun j i => x i j
  have opt (j) := best (p j) (a j) (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  choose y hy hs hv using fun j => (opt j).2.1
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i j => y j i, ⟨fun i j => (hy j i).1, hs⟩, fun i j => (hy j i).2, ?_⟩
    unfold dot
    rw [Finset.sum_comm (f := fun i j => (b i).q (x i) j * y j i)]
    exact Finset.sum_congr rfl fun j _ => hv j
  · rintro _ ⟨z, hz, hz', rfl⟩
    unfold dot
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (opt j).2.2 (fun i => z i j)
      (fun i => ⟨hz.1 i j, hz' i j⟩) (hz.2 j)

private lemma sum_get {α : Type} (L : List α) (f : α → ℝ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  calc
    _ = (List.map f (List.ofFn L.get)).sum := by rw [List.map_ofFn, List.sum_ofFn]; rfl
    _ = _ := by rw [List.ofFn_get]

private lemma mass_nonneg {m : ℕ} (H : FrozenHistory m) (j : Fin m) (w : ℝ) :
    0 ≤ layerMass H j w := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (e.amount.2 j).1 (by split <;> norm_num)

private lemma mass_append {m : ℕ} (H K : FrozenHistory m) (j : Fin m) (w : ℝ) :
    layerMass (H ++ K) j w = layerMass H j w + layerMass K j w := by
  simp [layerMass]

private lemma mass_integrable {m : ℕ} (H : FrozenHistory m) (j : Fin m) (F : ℝ → ℝ)
    (h0 : F 0 = 0) : IntegrableOn (fun w => F (layerMass H j w)) (Set.Ioi 0) := by
  induction H generalizing F with
  | nil => simp [layerMass, h0]
  | cons a H ih =>
    let I := Set.Iic (a.price j)
    have hi : MeasurableSet I := measurableSet_Iic
    let μ := volume.restrict (Set.Ioi (0:ℝ))
    have hμ : μ I ≠ ⊤ := by
      unfold μ I
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
      simp [Real.volume_Ioc]
    have hf : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w)) I μ := by
      have h := (ih (fun t => F (a.amount.1 j + t) - F (a.amount.1 j)) (by simp))
      have h' : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w) - F (a.amount.1 j)) I μ :=
        Integrable.integrableOn h
      simpa [Pi.add_def] using h'.add (integrableOn_const (C := F (a.amount.1 j)) hμ)
    have hg : IntegrableOn (fun w => F (layerMass H j w)) Iᶜ μ :=
      Integrable.integrableOn (ih F h0)
    have hfun : (fun w => F (layerMass (a::H) j w)) = I.piecewise
        (fun w => F (a.amount.1 j + layerMass H j w)) (fun w => F (layerMass H j w)) := by
      funext w
      by_cases h : w ≤ a.price j <;> simp [layerMass, I, Set.piecewise, h]
    rw [hfun]
    exact Integrable.piecewise hi hf hg

private lemma gamma_pos : 0 < gamma := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma split_int {m : ℕ} (H : FrozenHistory m) (j : Fin m) :
    IntegrableOn (fun w => splitFunction (a6Layer H j w)) (Set.Ioi 0) :=
  mass_integrable H j (fun t => splitFunction (min 1 t)) (by simp [splitFunction])

private lemma frozenFD {m : ℕ} (H : FrozenHistory m) (hh : H.Valid) :
    historyFD H = ∑ j, ∫ w in Set.Ioi (0:ℝ), min 1 (layerMass H j w) := by
  unfold historyFD
  rw [fdCake _ _ (fun i j => hh _ (List.get_mem H i) j) (fun i => (H.get i).amount.2)]
  apply Finset.sum_congr rfl
  intro j _
  unfold cake
  congr 1
  funext w
  exact congrArg (min (1:ℝ)) (sum_get H (fun e => e.amount.1 j * (if w ≤ e.price j then 1 else 0)))

private lemma capInt {m : ℕ} (H : FrozenHistory m) (j : Fin m) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun w => min c (layerMass H j w)) (Set.Ioi 0) :=
  mass_integrable H j (min c) (min_eq_right hc)

private lemma priceInt (a p : ℝ) (hp : 0 ≤ p) :
    IntegrableOn (fun w => a * (if w ≤ p then 1 else 0)) (Set.Ioi (0:ℝ)) ∧
    (∫ w in Set.Ioi (0:ℝ), a * (if w ≤ p then 1 else 0)) = p * a := by
  have h := linearCake (fun _ : Fin 1 => p) (fun _ => a) (fun _ => hp)
  unfold mass at h
  simpa using h

private lemma positiveGrad {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) {x : Vec m}
    (hx : x ∈ orthant m) (j : Fin m) : 0 ≤ gradient v x j := by
  let e : Vec m := Pi.single j 1
  have he : 0 ≤ e := Pi.single_nonneg.mpr zero_le_one
  let f := fun t : ℝ => x + t • e
  have hmap : Set.MapsTo f (Set.Ici 0) (orthant m) :=
    fun t ht => add_nonneg hx (smul_nonneg ht he)
  have h0 : f 0 = x := by simp [f]
  have hd : HasDerivAt f e 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have h := ((hv.2.2.2.1 _ (hmap (show (0:ℝ) ∈ Set.Ici 0 by simp))).hasFDerivWithinAt.comp_hasDerivWithinAt
    0 hd.hasDerivWithinAt hmap).nonneg_of_monotoneOn (uniqueDiffWithinAt_Ici 0).accPt
      (fun a ha b hb hab => hv.2.2.1 (hmap ha) (hmap hb)
        (add_le_add_right (smul_le_smul_of_nonneg_right hab he) _))
  rw [h0] at h
  exact h

private lemma positivePrice {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (x : Cube m) (j : Fin m) :
    0 ≤ aumann v x.1 j := by
  apply setIntegral_nonneg measurableSet_Icc
  exact fun t ht => positiveGrad hv (smul_nonneg ht.1 (show 0 ≤ x.1 from fun k => (x.2 k).1)) j

private lemma reachableValid {m : ℕ} {H : FrozenHistory m} (h : A6Reachable H) : H.Valid := by
  induction h with
  | initial => simp [FrozenHistory.Valid]
  | @step H v x _ hv _ ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ih a ha
    · rw [List.mem_singleton.mp ha]; exact positivePrice hv x

private lemma priceExact {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (x : Cube m) :
    v x.1 = dot (aumann v x.1) x.1 := by
  let f := fun t : ℝ => t • x.1
  have hmap : Set.MapsTo f (Set.Ici 0) (orthant m) :=
    fun t ht => smul_nonneg ht (show 0 ≤ x.1 from fun j => (x.2 j).1)
  have hc : Continuous f := continuous_id.smul continuous_const
  let D := fun t => fderivWithin ℝ v (orthant m) (f t)
  have hd : ContinuousOn D (Set.Icc 0 1) :=
    hv.2.2.2.2.1.continuousOn.comp hc.continuousOn (fun _ ht => hmap ht.1)
  have hD : ContinuousOn (fun t => D t x.1) (Set.Icc 0 1) := hd.clm_apply continuousOn_const
  have deriv : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (v ∘ f) (D t x.1) t := by
    intro t ht
    have hf : HasDerivAt f x.1 t := by simpa [f] using (hasDerivAt_id' t).smul_const x.1
    exact ((hv.2.2.2.1 _ (hmap ht.1.le)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hf.hasDerivWithinAt hmap).hasDerivAt (Ici_mem_nhds ht.1)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hv.2.2.2.1.continuousOn.comp hc.continuousOn (fun _ ht => hmap ht.1)) deriv
    (hD.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at ft
  have ee : (fun t => D t x.1) = fun t => ∑ j, D t (Pi.single j 1) * x.1 j := by
    funext t
    calc
      _ = D t (∑ j, Pi.single j (x.1 j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        have eq : (Pi.single j (x.1 j) : Vec m) = x.1 j • (Pi.single j 1 : Vec m) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [eq, map_smul, smul_eq_mul, mul_comm]
  have hint (j : Fin m) (_ : j ∈ Finset.univ) :
      IntegrableOn (fun t => D t (Pi.single j 1) * x.1 j) (Set.Icc 0 1) :=
    ((hd.clm_apply continuousOn_const).mul continuousOn_const).integrableOn_Icc
  rw [ee, integral_finsetSum _ hint] at ft
  simp only [integral_mul_const, Function.comp_apply, show f 0 = 0 by simp [f],
    show f 1 = x.1 by simp [f], hv.1, sub_zero] at ft
  exact ft.symm

private lemma layerBound (a d u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (hd : 0 ≤ d) (hdu : d ≤ u)
    (ha1 : a ≤ 1) :
    let b := min 1 (a+d)
    gamma * (d - splitFunction b * u + splitFunction b - splitFunction a) ≤ b-a := by
  intro b
  have hb : a ≤ b := le_min ha1 (le_add_of_nonneg_right hd)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (b-1)).le
  rw [← Real.exp_add, show b-1+(a-b) = a-1 by ring] at he
  have hn : 0 ≤ Real.exp (b-1) - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have gp := gamma_pos
  have hc (z : ℝ) : gamma * splitFunction z = Real.exp (z-1) - Real.exp (-1) :=
    mul_div_cancel₀ _ gp.ne'
  rw [show gamma * (d - splitFunction b * u + splitFunction b - splitFunction a) =
    gamma * d - gamma * splitFunction b * u + gamma * splitFunction b - gamma * splitFunction a by ring,
    hc, hc]
  have h := mul_le_mul_of_nonneg_left hdu hn
  unfold gamma
  by_cases hsat : 1 ≤ a+d
  · have eq : b = 1 := min_eq_left hsat
    rw [eq, sub_self, Real.exp_zero] at he h ⊢
    linarith only [he, h]
  · have eq : b = a+d := min_eq_right (le_of_not_ge hsat)
    rw [eq] at he h ⊢
    linarith only [he, h]

private lemma gain {m : ℕ} (H : FrozenHistory m) {v : Vec m → ℝ} (hv : DRConcave v)
    (x : Cube m) (j : Fin m) :
    let K := H ++ [freeze (drBuyer v) x]
    gamma * (aumann v x.1 j * x.1 j - a6Alpha K j * x.1 j + a6Alpha K j - a6Alpha H j) ≤
      (∫ w in Set.Ioi (0:ℝ), min 1 (layerMass K j w)) -
      (∫ w in Set.Ioi (0:ℝ), min 1 (layerMass H j w)) := by
  intro K
  have hi := priceInt (x.1 j) _ (positivePrice hv x j)
  have hk := split_int K j
  have hh := split_int H j
  have hi' := hk.mul_const (x.1 j)
  have hr := ((hi.1.sub hi').add hk).sub hh
  unfold a6Alpha
  rw [← hi.2, ← integral_mul_const, ← integral_sub' hi.1 hi', ← integral_add' (hi.1.sub hi') hk,
    ← integral_sub' ((hi.1.sub hi').add hk) hh, ← integral_const_mul,
    ← integral_sub (capInt K j zero_le_one) (capInt H j zero_le_one)]
  refine integral_mono (hr.const_mul gamma) ((capInt K j zero_le_one).sub (capInt H j zero_le_one)) ?_
  intro w
  let d := x.1 j * (if w ≤ aumann v x.1 j then 1 else 0)
  have hd : 0 ≤ d := mul_nonneg (x.2 j).1 (by split <;> norm_num)
  have hu : d ≤ x.1 j := mul_le_of_le_one_right (x.2 j).1 (by split <;> norm_num)
  have heq : min 1 (layerMass K j w) = min 1 (min 1 (layerMass H j w) + d) := by
    have h : layerMass K j w = layerMass H j w + d := by
      rw [mass_append]; simp [layerMass, freeze, drBuyer, d]
    rw [h]
    simp only [min_def]
    split_ifs <;> linarith
  simp only [a6Layer, heq, Pi.sub_apply, Pi.add_apply]
  exact layerBound _ d _ (le_min zero_le_one (mass_nonneg H j w)) (x.2 j).1 hd hu (min_le_left _ _)

theorem solution {m : ℕ} (H : FrozenHistory m) (hH : A6Reachable H)
    (v : Vec m → ℝ) (hv : DRConcave v) (x : Cube m) (hx : condition1 H v x) :
    let H' := H ++ [freeze (drBuyer v) x]
    gamma * (v x.1 - dot (a6Alpha H') x.1 +
      (∑ j, a6Alpha H' j) - (∑ j, a6Alpha H j)) ≤ historyFD H' - historyFD H := by
  intro H'
  have hK : H'.Valid := reachableValid (A6Reachable.step hH hv hx)
  rw [priceExact hv x, frozenFD H' hK, frozenFD H (reachableValid hH)]
  unfold dot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => gain H hv x j
