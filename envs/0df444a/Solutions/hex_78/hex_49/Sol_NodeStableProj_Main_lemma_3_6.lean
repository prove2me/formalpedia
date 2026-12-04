-- Prove2me | solution 1 for NodeStableProj.Main.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:32:15.478152+00:00
-- url     : https://prove2.me/submissions/0c6851e6-f472-4eb7-bbde-d7d5dfd921e5

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection

section
open MeasureTheory Set

namespace NodeStableProj.Dev.Lap
open PrivLearn.Generic

lemma lap_Ici (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Ici t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  unfold laplace
  rw [withDensity_apply _ measurableSet_Ici]
  have e : ∀ x ∈ Ici t, ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) =
      ENNReal.ofReal (Real.exp ((-(1/b)) * x) / (2 * b)) := by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx)]; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ici e]
  have hneg : -(1/b) < 0 := by rw [neg_lt_zero]; positivity
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_mul_Ioi hneg]
    congr 1
    have : (-(1/b)) * t = -t / b := by ring
    rw [this]
    field_simp
  · exact (integrableOn_exp_mul_Ioi hneg t).div_const _
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma lap_Iic (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Iic (-t)) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  rw [← lap_Ici b t hb ht]
  unfold laplace
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ici]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) (Ici t)
  simp only [abs_neg] at this
  rw [← this]
  congr 2
  ext x; simp

lemma lap_prob (b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (laplace b) := by
  constructor
  have h1 : (Iio (0:ℝ)) ∪ Ici 0 = univ := Iio_union_Ici
  rw [← h1, measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
  have h2 : laplace b (Iio 0) = laplace b (Iic (-0)) := by
    rw [neg_zero]
    have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, lap_Iic b 0 hb le_rfl, lap_Ici b 0 hb le_rfl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp
  norm_num

lemma lap_tail (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b {x | t ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-t / b)) := by
  have h : {x : ℝ | t ≤ |x|} ⊆ Ici t ∪ Iic (-t) := by
    intro x hx
    change t ≤ |x| at hx
    rcases le_abs.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [mem_Iic]; linarith)
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [lap_Ici b t hb ht, lap_Iic b t hb ht, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end NodeStableProj.Dev.Lap
end

section
open MeasureTheory

namespace NodeStableProj.Dev.L36
open NodeStableProj.Main PrivLearn.Generic NodeStableProj.Dev.Lap

def cnt (u : ℕ) (l : List (ℕ × ℕ)) : ℕ := l.countP (fun p => decide (p.1 = u ∨ p.2 = u))

def Inv (τ k : ℝ) (d : Detector) : Prop :=
  (d.flag = true → τ - k < d.count) ∧ (d.flag = false → d.count < τ + k)

lemma inc_inv (τ k : ℝ) (noise : ℕ → ℝ) (a : ℝ) (d : Detector) (h0 : |noise 0| < k / 2)
    (h1 : d.flag = false → |noise (d.calls + 1)| < k / 2) (hI : Inv τ k d) :
    Inv τ k (d.increment τ noise a) ∧ (d.increment τ noise a).calls = d.calls + 1 := by
  unfold Detector.increment
  by_cases hf : d.flag = true
  · rw [if_pos hf]; exact ⟨hI, rfl⟩
  · rw [if_neg hf]
    refine ⟨?_, rfl⟩
    have h2 := h1 (by simpa using hf)
    rw [abs_lt] at h0 h2
    constructor
    · intro h
      simp only [decide_eq_true_eq] at h
      show τ - k < d.count + a
      linarith
    · intro h
      simp only [decide_eq_false_iff_not, not_lt] at h
      show d.count + a < τ + k
      linarith

lemma step_det_a (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) (hab : a ≠ b) :
    ∃ x : ℝ, (alg1Step D Dhat G ν st (a, b)).det a =
      (st.det a).increment (((D : ℝ) + Dhat) / 2) (ν a) x := by
  unfold alg1Step
  simp only [Function.update_of_ne hab, Function.update_self]
  exact ⟨_, rfl⟩

lemma step_det_b (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) :
    ∃ x : ℝ, (alg1Step D Dhat G ν st (a, b)).det b =
      (st.det b).increment (((D : ℝ) + Dhat) / 2) (ν b) x := by
  unfold alg1Step
  simp only [Function.update_self]
  exact ⟨_, rfl⟩

lemma step_det_other (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b w : ℕ)
    (ha : w ≠ a) (hb : w ≠ b) : (alg1Step D Dhat G ν st (a, b)).det w = st.det w := by
  show Function.update (Function.update st.det a _) b _ w = _
  rw [Function.update_of_ne hb, Function.update_of_ne ha]

lemma fold_inv (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (k : ℝ) (u M : ℕ)
    (hτ : 0 < ((D : ℝ) + Dhat) / 2 + k)
    (h0 : |ν u 0| < k / 2) (h1 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ M → |ν u ℓ| < k / 2) :
    ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < p.2) → cnt u l ≤ M →
      Inv (((D : ℝ) + Dhat) / 2) k ((l.foldl (alg1Step D Dhat G ν) Alg1State.init).det u) ∧
      ((l.foldl (alg1Step D Dhat G ν) Alg1State.init).det u).calls = cnt u l := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨?_, rfl⟩
    constructor
    · intro h; simp [Alg1State.init, Detector.init] at h
    · intro _; simpa [Alg1State.init, Detector.init] using hτ
  | append_singleton l p ih =>
    intro hlt hM
    obtain ⟨a, b⟩ := p
    have hab : a < b := hlt (a, b) (by simp)
    have hc : cnt u (l ++ [(a, b)]) = cnt u l + (if a = u ∨ b = u then 1 else 0) := by
      simp [cnt, List.countP_append, List.countP_cons]
    have ih' := ih (fun q hq => hlt q (by simp [hq])) (by omega)
    obtain ⟨hI, hcalls⟩ := ih'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := l.foldl (alg1Step D Dhat G ν) Alg1State.init with hst
    by_cases hu : a = u ∨ b = u
    · rw [if_pos hu] at hc
      have hbound : (st.det u).flag = false → |ν u ((st.det u).calls + 1)| < k / 2 :=
        fun _ => h1 _ (by omega) (by omega)
      have : ∃ x : ℝ, (alg1Step D Dhat G ν st (a, b)).det u =
          (st.det u).increment (((D : ℝ) + Dhat) / 2) (ν u) x := by
        rcases hu with rfl | rfl
        · exact step_det_a D Dhat G ν st a b hab.ne
        · exact step_det_b D Dhat G ν st a b
      obtain ⟨x, hx⟩ := this
      have := inc_inv _ k (ν u) x (st.det u) h0 hbound hI
      rw [hx, hc]
      exact ⟨this.1, by rw [this.2, hcalls]⟩
    · rw [if_neg hu] at hc
      rw [not_or] at hu
      rw [step_det_other D Dhat G ν st a b u (Ne.symm hu.1) (Ne.symm hu.2), hc]
      exact ⟨hI, by omega⟩

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 < p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := hp
  exact ⟨huv, hu, hv⟩

lemma lexPairs_nodup (V : Finset ℕ) : (lexPairs V).Nodup := by
  unfold lexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (f := fun v : ℕ => (_, v)) (fun x y h => by simpa using h)
    exact (Finset.sort_nodup _ _).filter _
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x _ y _ hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have := congrArg Prod.fst hw
    simp only at this
    exact hxy this.symm

lemma cnt_lexPairs (V : Finset ℕ) (u : ℕ) (hu : u ∈ V) : cnt u (lexPairs V) ≤ V.card - 1 := by
  unfold cnt
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((lexPairs_nodup V).filter _), ← Finset.card_erase_of_mem hu]
  refine le_trans (Finset.card_le_card (t := (V.erase u).image fun v => (min u v, max u v)) ?_)
    Finset.card_image_le
  intro p hp
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨hp, h⟩ := hp
  obtain ⟨hlt, h1, h2⟩ := lexPairs_lt V p hp
  rw [Finset.mem_image]
  obtain ⟨p1, p2⟩ := p
  simp only at hlt h1 h2 h
  rcases h with rfl | rfl
  · exact ⟨p2, Finset.mem_erase.2 ⟨by omega, h2⟩, by rw [min_eq_left hlt.le, max_eq_right hlt.le]⟩
  · exact ⟨p1, Finset.mem_erase.2 ⟨by omega, h1⟩, by rw [min_eq_right hlt.le, max_eq_left hlt.le]⟩

lemma state_inv (D Dhat : ℕ) (hD : 0 < D) (hDD : D < Dhat) (G : Graph) (ν : ℕ → ℕ → ℝ) (k : ℝ)
    (hk : 0 ≤ k) (u : ℕ) (hu : u ∈ G.V)
    (h0 : |ν u 0| < k / 2) (h1 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ G.V.card - 1 → |ν u ℓ| < k / 2)
    (st : Alg1State) (hst : st ∈ alg1States D Dhat G ν) :
    Inv (((D : ℝ) + Dhat) / 2) k (st.det u) := by
  unfold alg1States at hst
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
  rw [List.getElem_scanl]
  have hτ : 0 < ((D : ℝ) + Dhat) / 2 + k := by
    have : (0:ℝ) < D := by exact_mod_cast hD
    have : (0:ℝ) ≤ Dhat := by positivity
    linarith
  refine (fold_inv D Dhat G ν k u (G.V.card - 1) hτ h0 h1 _ ?_ ?_).1
  · exact fun p hp => (lexPairs_lt _ p (List.mem_of_mem_take hp)).1
  · exact le_trans ((List.take_sublist _ _).countP_le) (cnt_lexPairs G.V u hu)

theorem chk_lemma_3_6 : ∃ c1 : ℝ, 0 < c1 ∧ SVTAccuracy c1 := by
  refine ⟨24, by norm_num, ?_⟩
  intro n G β D Dhat εt hn hβ0 hβ2 hD hDD hε
  set k : ℝ := 24 * Real.log (n / β) / εt with hk
  set V := G.V with hV
  have hsc : ∀ j : Fin V.card, 0 < (if (j:ℕ) = 0 then 2 / εt else 4 / εt) := by
    intro j; split <;> positivity
  haveI : ∀ j : Fin V.card, IsProbabilityMeasure
      (laplace (if (j:ℕ) = 0 then 2 / εt else 4 / εt)) := fun j => lap_prob _ (hsc j)
  have hP : IsProbabilityMeasure (noiseLaw εt V) := by unfold noiseLaw; infer_instance
  set good : Set (↥V → Fin V.card → ℝ) := {ν | ∀ u j, |ν u j| < k / 2} with hgood
  have hgm : MeasurableSet good := by
    have : good = ⋂ u, ⋂ j, {ν : ↥V → Fin V.card → ℝ | |ν u j| < k / 2} := by
      ext; simp [hgood]
    rw [this]
    refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun j => ?_
    exact measurableSet_lt (by fun_prop) measurable_const
  have hbad : noiseLaw εt V goodᶜ ≤ ENNReal.ofReal β := by
    rcases Nat.eq_zero_or_pos V.card with h0 | hpos
    · have : goodᶜ = ∅ := by
        rw [Set.compl_empty_iff]; ext ν
        simp only [hgood, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro u j
        exact absurd j.2 (by omega)
      rw [this]; simp
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_trans hpos hn)
    have hnb : 1 < (n:ℝ) / β := by
      rw [one_lt_div hβ0]; linarith
    have hL : 0 < Real.log (n / β) := Real.log_pos hnb
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have hone : ∀ (u : ↥V) (j : Fin V.card),
        noiseLaw εt V {ν | k / 2 ≤ |ν u j|} ≤ ENNReal.ofReal ((β / n) ^ 3) := by
      intro u j
      have hS : MeasurableSet {x : ℝ | k / 2 ≤ |x|} :=
        measurableSet_le measurable_const (by fun_prop)
      have e1 : noiseLaw εt V {ν | k / 2 ≤ |ν u j|} =
          laplace (if (j:ℕ) = 0 then 2 / εt else 4 / εt) {x | k / 2 ≤ |x|} := by
        have m1 := measurePreserving_eval (fun _ : ↥V => Measure.pi fun j : Fin V.card =>
          laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) u
        have m2 := measurePreserving_eval (fun j : Fin V.card =>
          laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) j
        exact (m2.comp m1).measure_preimage hS.nullMeasurableSet
      rw [e1]
      refine (lap_tail _ _ (hsc j) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have e2 : (β / n) ^ 3 = Real.exp (-(3 * Real.log (n / β))) := by
        have : Real.exp (-(3 * Real.log (n / β))) = (Real.exp (-Real.log (n/β))) ^ 3 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [this, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [e2, Real.exp_le_exp]
      have hkε : k * εt = 24 * Real.log (n / β) := by rw [hk]; field_simp
      split
      · have : -(k / 2) / (2 / εt) = -(k * εt) / 4 := by field_simp; ring
        rw [this, hkε]; linarith
      · have : -(k / 2) / (4 / εt) = -(k * εt) / 8 := by field_simp; ring
        rw [this, hkε]; linarith
    have hsub : goodᶜ = ⋃ u : ↥V, ⋃ j : Fin V.card, {ν | k / 2 ≤ |ν u j|} := by
      ext ν; simp [hgood, not_lt]
    rw [hsub]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => (measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun j _ => hone u j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
    have hc : (V.card : ℝ) ≤ n := by exact_mod_cast hn
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (V.card:ℝ) * ((V.card:ℝ) * (β / n) ^ 3) ≤ n * (n * (β / n) ^ 3) := by gcongr
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have h2 : (n:ℝ) * (n * (β / n) ^ 3) = β ^ 3 / n := by field_simp
    have h3 : β ^ 3 / n ≤ β := by
      rw [div_le_iff₀ (by positivity)]
      have : β ^ 3 ≤ β := by
        have : β ^ 2 ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    linarith
  have hge : ENNReal.ofReal (1 - β) ≤ noiseLaw εt V good := by
    have h1 := prob_add_prob_compl (μ := noiseLaw εt V) hgm
    rw [ENNReal.ofReal_sub _ hβ0.le, ENNReal.ofReal_one, tsub_le_iff_right, ← h1]
    gcongr
  refine hge.trans (measure_mono ?_)
  intro ν hν
  have key : ∀ u ∈ V, |extendNoise ν u 0| < k / 2 ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ V.card - 1 → |extendNoise ν u ℓ| < k / 2 := by
    intro u hu
    have hpos : 0 < V.card := Finset.card_pos.2 ⟨u, hu⟩
    have : ∀ ℓ < V.card, |extendNoise ν u ℓ| < k / 2 := by
      intro ℓ hℓ
      unfold extendNoise
      rw [dif_pos hu, dif_pos hℓ]
      exact hν _ _
    exact ⟨this 0 hpos, fun ℓ _ h => this ℓ (by omega)⟩
  have hre : ∀ x : ℝ, 24 * x / εt / 2 = (24 * x / εt) / 2 := fun _ => rfl
  refine ⟨key, fun st hst u hu => ?_⟩
  have hpos : 0 < V.card := Finset.card_pos.2 ⟨u, hu⟩
  have hnb : 1 < (n:ℝ) / β := by
    rw [one_lt_div hβ0]
    have : (1:ℝ) ≤ n := by exact_mod_cast (le_trans hpos hn)
    linarith
  have hk0 : 0 ≤ k := by
    have := Real.log_pos hnb
    rw [hk]; positivity
  have hI := state_inv D Dhat hD hDD G (extendNoise ν) k hk0 u hu (key u hu).1 (key u hu).2 st hst
  constructor
  · intro h
    by_contra hc
    have := hI.1 (by simpa using hc)
    linarith
  · intro h
    by_contra hc
    have := hI.2 (by simpa using hc)
    linarith

end NodeStableProj.Dev.L36
end

theorem solution : type_of% @NodeStableProj.Dev.L36.chk_lemma_3_6 := @NodeStableProj.Dev.L36.chk_lemma_3_6
