-- Prove2me | solution 1 for NodeStableProj.Main.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:37:49.139633+00:00
-- url     : https://prove2.me/submissions/b9a4c6bf-85d4-41aa-a524-e93449cadbe0

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_72.hex_4d.Def_NodeStableProj_Main_Release
import Definitions.hex_9b.hex_f5.Def_NodeStableProj_Main_Stability
import Theorems.hex_9c.hex_93.Thm_NodeStableProj_Main_lemma_3_3_stability
import Theorems.hex_c8.hex_b6.Thm_NodeStableProj_Main_lemma_3_3_projection
import Theorems.hex_c2.hex_07.Thm_NodeStableProj_Main_app_C_size_estimate
import Theorems.hex_9e.hex_05.Thm_NodeStableProj_Main_app_C_adaptive_composition
import Theorems.hex_a0.hex_12.Thm_NodeStableProj_Main_theorem_3_5_program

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

end NodeStableProj.Dev.L36
end

section
/-! Theorem 3.5 from the program statement. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NodeStableProj.Dev.T35
open NodeStableProj.Release

open NodeStableProj.Main in
/-- The program statement left for the program verification: an admissible program whose output law
is the idealized release law (for some fixed fallback rules `F D̂`), and which halts within the time
bound of item (4). -/
def ProgramStatement : Prop :=
  ∃ P : Program, Admissible P ∧
    (∃ F : ℕ → Graph → Graph, (∀ Dh : ℕ, IsFallbackRule (Dh : ℝ) (F Dh)) ∧
      ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        releaseProgramLaw P D ε δ vs es = idealRelease F D ε δ G) ∧
    (∀ c c' : ℝ, 0 < c → 0 < c' → ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ)
      (es : List (ℕ × ℕ)),
      1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
      2 ≤ G.V.card → 2 ≤ G.E.card → (G.V.card : ℝ) ≤ c' * G.E.card →
      δ ≤ 1 / 2 → c / G.V.card ≤ ε →
      HaltsWithin P (releaseInit D ε δ vs es)
        (C * G.E.card * Real.log (G.V.card / δ)))

open NodeStableProj.Main PrivLearn.Generic NodeStableProj.Dev.Lap NodeStableProj.Dev.L36

/-! ### The accuracy lemma with `c₁ = 24` (the proof of Lemma 3.6) -/

lemma acc24 : SVTAccuracy 24 := by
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

/-! ### Measurability of Algorithm 1 -/

/-- A function with finite range and measurable fibres. -/
def FM {X α : Type*} [MeasurableSpace X] (f : X → α) : Prop :=
  (Set.range f).Finite ∧ ∀ y, MeasurableSet (f ⁻¹' {y})

lemma FM.preimage {X α : Type*} [MeasurableSpace X] {f : X → α} (hf : FM f) (S : Set α) :
    MeasurableSet (f ⁻¹' S) := by
  have : f ⁻¹' S = ⋃ y ∈ S ∩ Set.range f, f ⁻¹' {y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨f x, ⟨h, x, rfl⟩, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy.1⟩
  rw [this]
  exact MeasurableSet.biUnion (hf.1.inter_of_right S).countable fun y _ => hf.2 y

lemma FM.const {X α : Type*} [MeasurableSpace X] (a : α) : FM (fun _ : X => a) :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => MeasurableSet.const _⟩

lemma FM.bind {X α β : Type*} [MeasurableSpace X] {f : X → α} (hf : FM f) {g : α → X → β}
    (hg : ∀ a, FM (g a)) : FM (fun x => g (f x) x) := by
  constructor
  · refine (hf.1.biUnion fun a _ => (hg a).1).subset ?_
    rintro _ ⟨x, rfl⟩
    exact Set.mem_biUnion (Set.mem_range_self x) (Set.mem_range_self x)
  · intro y
    have : (fun x => g (f x) x) ⁻¹' {y} = ⋃ a ∈ Set.range f, f ⁻¹' {a} ∩ g a ⁻¹' {y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        exists_prop]
      constructor
      · intro h; exact ⟨f x, ⟨x, rfl⟩, rfl, h⟩
      · rintro ⟨a, _, rfl, h⟩; exact h
    rw [this]
    exact MeasurableSet.biUnion hf.1.countable fun a _ => (hf.2 a).inter ((hg a).2 y)

lemma FM.comp {X α β : Type*} [MeasurableSpace X] {f : X → α} (hf : FM f) (g : α → β) :
    FM (fun x => g (f x)) :=
  hf.bind (g := fun a _ => g a) fun a => FM.const (g a)

lemma FM.measurable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α] {f : X → α}
    (hf : FM f) : Measurable f := fun S _ => hf.preimage S

lemma FM.decide {X : Type*} [MeasurableSpace X] {p : X → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : FM (fun x => decide (p x)) := by
  refine ⟨Set.toFinite _, fun b => ?_⟩
  cases b
  · have : (fun x => Decidable.decide (p x)) ⁻¹' {false} = {x | p x}ᶜ := by ext x; simp
    rw [this]; exact hp.compl
  · have : (fun x => Decidable.decide (p x)) ⁻¹' {true} = {x | p x} := by ext x; simp
    rw [this]; exact hp

def incB (b : ℝ) (d : Detector) (c : Bool) : Detector :=
  if d.flag then { d with calls := d.calls + 1 }
  else { count := d.count + b, flag := c, calls := d.calls + 1 }

lemma increment_eq (τ : ℝ) (noise : ℕ → ℝ) (b : ℝ) (d : Detector) :
    d.increment τ noise b =
      incB b d (decide (τ + noise 0 < d.count + b + noise (d.calls + 1))) := rfl

section
variable {X : Type*} [MeasurableSpace X] (D Dhat : ℕ) (G : Graph) (N : X → ℕ → ℕ → ℝ)

lemma FM_step (hN : ∀ u j, Measurable (fun x => N x u j)) (st : Alg1State) (p : ℕ × ℕ) :
    FM (fun x => alg1Step D Dhat G (N x) st p) := by
  have key : ∀ (w : ℕ) (a : ℝ) (d : Detector),
      FM (fun x => d.increment (((D : ℝ) + Dhat) / 2) (N x w) a) := by
    intro w a d
    simp only [increment_eq]
    refine (FM.decide ?_).comp (incB a d)
    exact measurableSet_lt (measurable_const.add (hN _ _)) (measurable_const.add (hN _ _))
  let add : Bool := decide (s(p.1, p.2) ∈ G.E) && !(st.det p.1).flag && !(st.det p.2).flag
  let a : ℝ := if add then 1 else 0
  exact (key p.1 a (st.det p.1)).bind
    (g := fun du x =>
      let dv := (st.det p.2).increment (((D : ℝ) + Dhat) / 2) (N x p.2) a
      ({ det := Function.update (Function.update st.det p.1 du) p.2 dv
         H := if add then insert s(p.1, p.2) st.H else st.H
         bad := st.bad || badStep D Dhat (st.det p.1) du || badStep D Dhat (st.det p.2) dv }
        : Alg1State))
    (fun du => (key p.2 a (st.det p.2)).comp (fun dv =>
      ({ det := Function.update (Function.update st.det p.1 du) p.2 dv
         H := if add then insert s(p.1, p.2) st.H else st.H
         bad := st.bad || badStep D Dhat (st.det p.1) du || badStep D Dhat (st.det p.2) dv }
        : Alg1State)))

lemma FM_foldl (hN : ∀ u j, Measurable (fun x => N x u j)) (l : List (ℕ × ℕ)) :
    ∀ f : X → Alg1State, FM f → FM (fun x => l.foldl (alg1Step D Dhat G (N x)) (f x)) := by
  induction l with
  | nil => intro f hf; exact hf
  | cons p l ih =>
    intro f hf
    exact ih _ (hf.bind (g := fun st x => alg1Step D Dhat G (N x) st p)
      fun st => FM_step D Dhat G N hN st p)

lemma FM_final (hN : ∀ u j, Measurable (fun x => N x u j)) :
    FM (fun x => alg1Final D Dhat G (N x)) :=
  FM_foldl D Dhat G N hN _ _ (FM.const _)

end

lemma meas_ext (V : Finset ℕ) (u j : ℕ) :
    Measurable (fun ν : ↥V → Fin V.card → ℝ => extendNoise ν u j) := by
  unfold extendNoise
  by_cases h : u ∈ V
  · by_cases hj : j < V.card
    · simp only [h, hj, dif_pos]
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · simp only [h, hj, dif_pos, dif_neg, not_false_eq_true]
      exact measurable_const
  · simp only [h, dif_neg, not_false_eq_true]
    exact measurable_const

lemma alg1_prob (D Dhat : ℕ) (εt : ℝ) (hεt : 0 < εt) (F : Graph → Graph) (H : Graph) :
    IsProbabilityMeasure (alg1Law D Dhat εt F H) := by
  have : ∀ j : Fin H.V.card, IsProbabilityMeasure
      (laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) := fun j =>
    lap_prob _ (by split <;> positivity)
  have : IsProbabilityMeasure (noiseLaw εt H.V) := by unfold noiseLaw; infer_instance
  have hmo : Measurable (fun ν : ↥H.V → Fin H.V.card → ℝ => alg1Out D Dhat F H (extendNoise ν)) :=
    ((FM_final D Dhat H _ (meas_ext H.V)).comp
      (fun st => if st.bad then F H else H.withEdges st.H)).measurable
  unfold alg1Law
  exact Measure.isProbabilityMeasure_map hmo.aemeasurable

/-! ### The parameters -/

lemma log6 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 1 ≤ Real.log (6 / δ) := by
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ0]
  have h1 := Real.exp_one_lt_three
  have h2 := Real.exp_pos 1
  nlinarith

lemma lam_pos (ε δ : ℝ) (N : ℕ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN : 1 ≤ N) :
    0 < lamN ε δ N := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 1 < 18 * (N : ℝ) / δ := by
    rw [one_lt_div hδ0]; linarith
  have h3 := Real.log_pos h2
  have h4 : 0 < Real.sqrt (Real.log (6 / δ)) :=
    Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (log6 δ hδ0 hδ1))
  unfold lamN
  positivity

lemma D_lt (D : ℕ) (ε δ : ℝ) (N : ℕ) (hD : 1 ≤ D) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : 1 ≤ N) : D < dHat D ε δ N := by
  have hl := lam_pos ε δ N hε hδ0 hδ1 hN
  have : 0 < ⌈9216 * (lamN ε δ N * Real.sqrt D + lamN ε δ N ^ 2)⌉₊ := by
    rw [Nat.ceil_pos]; positivity
  unfold dHat; omega

lemma epsT_pos (D : ℕ) (ε δ : ℝ) (N : ℕ) (hD : 1 ≤ D) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : 1 ≤ N) : 0 < epsT D ε δ N := by
  have h1 := D_lt D ε δ N hD hε hδ0 hδ1 hN
  have h2 : (0:ℝ) < dHat D ε δ N := by
    have : 0 < dHat D ε δ N := by omega
    exact_mod_cast this
  have h3 : 0 < Real.log (6 / δ) := lt_of_lt_of_le one_pos (log6 δ hδ0 hδ1)
  have h4 : 0 < Real.sqrt ((dHat D ε δ N : ℝ) * Real.log (6 / δ)) :=
    Real.sqrt_pos.2 (mul_pos h2 h3)
  unfold epsT
  positivity

lemma gap_arith (a s Δ D Dh : ℝ) (ha : 0 ≤ a) (hD : 0 ≤ D) (hs : s ^ 2 = D)
    (hDh : Dh = D + Δ) (h : a * s + a ^ 2 ≤ Δ) (hs0 : 0 ≤ s) : a * Real.sqrt Dh ≤ Δ := by
  have h0 : 0 ≤ Δ := le_trans (by positivity) h
  have h1 : a ^ 2 * Dh ≤ Δ ^ 2 := by
    have h2 : a * s * (a * s + a ^ 2) ≤ (Δ - a ^ 2) * Δ := by
      refine mul_le_mul (by linarith) h (by positivity) ?_
      have := mul_nonneg ha hs0
      linarith
    have h3 : 0 ≤ a * s * a ^ 2 := mul_nonneg (mul_nonneg ha hs0) (sq_nonneg a)
    rw [hDh, ← hs]
    linear_combination h2 + h3
  have h4 : Real.sqrt (a ^ 2 * Dh) ≤ Real.sqrt (Δ ^ 2) := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha, Real.sqrt_sq h0] at h4

lemma gap_stab (D : ℕ) (ε δ : ℝ) (N : ℕ) (hD : 1 ≤ D) (hε : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hN : 1 ≤ N) :
    2 * 24 * Real.log (9 * N / (δ / 2)) / epsT D ε δ N ≤ (dHat D ε δ N : ℝ) - D ∧
      stabEps (dHat D ε δ N) (epsT D ε δ N) (δ / 2) ≤ ε / 2 := by
  have hl := lam_pos ε δ N hε hδ0 hδ1 hN
  have ht := epsT_pos D ε δ N hD hε hδ0 hδ1 hN
  have hlt := D_lt D ε δ N hD hε hδ0 hδ1 hN
  have hL := log6 δ hδ0 hδ1
  have h9 : 9 * (N:ℝ) / (δ / 2) = 18 * N / δ := by field_simp; ring
  have h3 : 3 / (δ / 2) = 6 / δ := by field_simp; ring
  set Dh := dHat D ε δ N with hDh
  have hDhpos : (0:ℝ) < Dh := by
    have : 0 < Dh := by omega
    exact_mod_cast this
  set L := Real.log (6 / δ) with hLdef
  set lam := lamN ε δ N with hlam
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hsD : 0 < Real.sqrt Dh := Real.sqrt_pos.2 hDhpos
  have hεt : epsT D ε δ N = ε / 4 / (Real.sqrt Dh * Real.sqrt L) := by
    unfold epsT
    rw [← hDh, ← hLdef, Real.sqrt_mul hDhpos.le]
    ring
  constructor
  · have hlog : Real.log (18 * N / δ) * Real.sqrt L = lam * (ε / 2) := by
      rw [hlam]; unfold lamN; rw [← hLdef]; field_simp
    have e : 2 * 24 * Real.log (9 * N / (δ / 2)) / epsT D ε δ N = 96 * lam * Real.sqrt Dh := by
      rw [h9, hεt, div_div_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination (48 * Real.sqrt Dh) * hlog
    rw [e]
    refine gap_arith (96 * lam) (Real.sqrt D) ((Dh:ℝ) - D) D Dh (by positivity) (Nat.cast_nonneg _)
      (Real.sq_sqrt (Nat.cast_nonneg _)) (by ring) ?_ (Real.sqrt_nonneg _)
    have hc : 9216 * (lam * Real.sqrt D + lam ^ 2) ≤
        (⌈9216 * (lam * Real.sqrt D + lam ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have e2 : (Dh : ℝ) = D + (⌈9216 * (lam * Real.sqrt D + lam ^ 2)⌉₊ : ℝ) := by
      rw [hDh]; unfold dHat; rw [← hlam]; push_cast; ring
    have : 0 ≤ lam * Real.sqrt D := mul_nonneg hl.le (Real.sqrt_nonneg _)
    rw [e2]
    linarith
  · unfold stabEps
    rw [h3, ← hLdef]
    set t := epsT D ε δ N with htdef
    have h1 : t * Real.sqrt (2 * Dh * L) = ε / 4 * Real.sqrt 2 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hεt]
      field_simp
    have h2 : (Dh:ℝ) * t * (Real.exp t - 1) / (Real.exp t + 1) ≤ Dh * t * t := by
      rw [div_le_iff₀ (by positivity)]
      have hexp : Real.exp t - 1 ≤ t * (Real.exp t + 1) := by
        have a1 := Real.add_one_le_exp (-t)
        rw [Real.exp_neg] at a1
        have a2 := Real.exp_pos t
        have a3 := mul_le_mul_of_nonneg_right a1 a2.le
        rw [inv_mul_cancel₀ a2.ne'] at a3
        nlinarith
      have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hDhpos.le ht.le)
      nlinarith
    have h4 : (Dh:ℝ) * t * t = (ε / 4) ^ 2 / L := by
      have a1 : Real.sqrt Dh ^ 2 = Dh := Real.sq_sqrt hDhpos.le
      have a2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
      have a3 : t ^ 2 = (ε / 4) ^ 2 / (Dh * L) := by
        rw [hεt, div_pow, mul_pow, a1, a2]
      rw [mul_assoc, ← sq, a3]
      field_simp
    have h5 : (ε / 4) ^ 2 / L ≤ (ε / 4) ^ 2 := div_le_self (sq_nonneg _) hL
    have h6 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have h7 : ε / 4 * Real.sqrt 2 ≤ ε / 4 * (3 / 2) :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    have h8 : (ε / 4) ^ 2 ≤ ε / 16 := by nlinarith
    linarith

/-! ### Padding -/

section Pad
variable (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N)

lemma lab_inj {a b : ℕ} (ha : a ∈ G.V) (hb : b ∈ G.V) (h : lab π a = lab π b) : a = b := by
  simp only [lab, dif_pos ha, dif_pos hb, add_left_inj] at h
  exact congrArg Subtype.val (π.injective (Fin.val_injective h))

lemma mem_of_map {e : Sym2 ℕ} (he : e ∈ G.E) {a : ℕ} (ha : a ∈ G.V)
    (h : lab π a ∈ Sym2.map (lab π) e) : a ∈ e := by
  obtain ⟨b, hb, hab⟩ := Sym2.mem_map.1 h
  rwa [lab_inj G π ha (G.edge_subset e he b hb) hab.symm]

lemma deg_pull (H : Graph) (hH : H.E ⊆ (padGraph G π).E) (u : ℕ) (hu : u ∈ G.V) :
    (G.withEdges (pull G π H)).deg u = H.deg (lab π u) := by
  have hE : (G.withEdges (pull G π H)).E = pull G π H := by
    show (pull G π H).filter (· ∈ G.E) = pull G π H
    exact Finset.filter_true_of_mem fun e he => (Finset.mem_filter.1 he).1
  unfold Graph.deg
  rw [hE]
  refine Finset.card_bij (fun e _ => Sym2.map (lab π) e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨(Finset.mem_filter.1 he.1).2, Sym2.mem_map.2 ⟨u, he.2, rfl⟩⟩
  · intro e he e' he' h
    have a := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
    have b := (Finset.mem_filter.1 (Finset.mem_filter.1 he').1).1
    ext x
    constructor
    · intro hx
      have hxV := G.edge_subset e a x hx
      exact mem_of_map G π b hxV (h ▸ Sym2.mem_map.2 ⟨x, hx, rfl⟩)
    · intro hx
      have hxV := G.edge_subset e' b x hx
      exact mem_of_map G π a hxV (h.symm ▸ Sym2.mem_map.2 ⟨x, hx, rfl⟩)
  · intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (hH hf.1)
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨he, hf.1⟩, mem_of_map G π he hu hf.2⟩, rfl⟩

lemma pad_bounded (D : ℝ) (hD : 0 ≤ D) (h : G.Bounded D) : (padGraph G π).Bounded D := by
  intro w _
  by_cases hw : ∃ u ∈ G.V, lab π u = w
  · obtain ⟨u, hu, rfl⟩ := hw
    have e := deg_pull G π (padGraph G π) (Finset.Subset.refl _) u hu
    have hp : pull G π (padGraph G π) = G.E :=
      Finset.filter_true_of_mem fun e he => Finset.mem_image_of_mem _ he
    have hG : G.withEdges (pull G π (padGraph G π)) = G := by
      rw [hp]; ext1
      · rfl
      · exact Finset.filter_true_of_mem fun _ h => h
    rw [hG] at e
    rw [← e]
    exact h u hu
  · have : (padGraph G π).deg w = 0 := by
      unfold Graph.deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf hwf
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hwf
      exact hw ⟨a, G.edge_subset e he a ha, rfl⟩
    rw [this]; simpa using hD

end Pad

/-! ### Almost-sure properties of the conditional law -/

lemma gmeas {β : Type*} [MeasurableSpace β] (f : Graph → β) : Measurable f := fun _ _ => trivial

lemma rall (O : Set ReleaseOutput) : MeasurableSet O := trivial

lemma gall (O : Set Graph) : MeasurableSet O := trivial

lemma rmeas (v : ℕ) : Measurable (releaseDeleteVertex v) := fun _ _ => trivial

lemma sum_apply_eq (F : ℕ → Graph → Graph) (D : ℕ) (ε δ : ℝ) (G : Graph) (N : ℕ)
    (O : Set ReleaseOutput) :
    condRelease F D ε δ G N O = ∑ π : ↥G.V ↪ Fin N, ((Fintype.card (↥G.V ↪ Fin N) : ℝ≥0∞))⁻¹ *
      alg1Law D (dHat D ε δ N) (epsT D ε δ N) (F (dHat D ε δ N)) (padGraph G π)
        ((fun H => releaseVal (pull G π H) (dHat D ε δ N)) ⁻¹' O) := by
  unfold condRelease
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (gmeas _) (rall O)]

lemma emb_card_ne (V : Finset ℕ) (N : ℕ) (h : V.card ≤ N) :
    Fintype.card (↥V ↪ Fin N) ≠ 0 := by
  have : Nonempty (↥V ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact Fintype.card_ne_zero

lemma cond_prob (F : ℕ → Graph → Graph) (D : ℕ) (ε δ : ℝ) (G : Graph) (N : ℕ)
    (hD : 1 ≤ D) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN : 1 ≤ N) (hV : G.V.card ≤ N) :
    IsProbabilityMeasure (condRelease F D ε δ G N) := by
  constructor
  rw [sum_apply_eq]
  have : ∀ π : ↥G.V ↪ Fin N,
      alg1Law D (dHat D ε δ N) (epsT D ε δ N) (F (dHat D ε δ N)) (padGraph G π)
        ((fun H => releaseVal (pull G π H) (dHat D ε δ N)) ⁻¹' Set.univ) = 1 := fun π => by
    have := alg1_prob D (dHat D ε δ N) (epsT D ε δ N) (epsT_pos D ε δ N hD hε hδ0 hδ1 hN)
      (F (dHat D ε δ N)) (padGraph G π)
    rw [Set.preimage_univ, measure_univ]
  simp only [this, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast emb_card_ne G.V N hV) (ENNReal.natCast_ne_top _)

def Good1 (D : ℕ) (G : Graph) (Dh : ℕ) (o : ReleaseOutput) : Prop :=
  ∃ (E : Finset (Sym2 ℕ)) (Dhat : ℕ),
    o = (some (E, Dhat) : Option (Finset (Sym2 ℕ) × ℕ)) ∧ Dhat = Dh ∧ D < Dhat ∧ E ⊆ G.E ∧
      (G.withEdges E).Bounded Dhat ∧ (G.Bounded D → E = G.E) ∧ G.EdgePreserving D (G.withEdges E)

lemma cond_ae (F : ℕ → Graph → Graph) (hF : ∀ Dh : ℕ, IsFallbackRule (Dh : ℝ) (F Dh))
    (D : ℕ) (ε δ : ℝ) (G : Graph) (N : ℕ)
    (hD : 1 ≤ D) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN : 1 ≤ N) :
    condRelease F D ε δ G N {o | ¬ Good1 D G (dHat D ε δ N) o} = 0 := by
  rw [sum_apply_eq]
  refine Finset.sum_eq_zero fun π _ => ?_
  refine mul_eq_zero_of_right _ ?_
  have hlt := D_lt D ε δ N hD hε hδ0 hδ1 hN
  have hproj := NodeStableProj.Main.lemma_3_3_projection D (dHat D ε δ N) (epsT D ε δ N)
    (by omega) hlt (epsT_pos D ε δ N hD hε hδ0 hδ1 hN) (F (dHat D ε δ N)) (hF _)
  have h1 := hproj.1.2.2 (padGraph G π)
  have h2 := hproj.2 (padGraph G π)
  have h3 := h1.and h2
  rw [ae_iff] at h3
  refine measure_mono_null (fun H hH => ?_) h3
  intro ⟨⟨hsp, hb, hid⟩, hep⟩
  apply hH
  have hE : (G.withEdges (pull G π H)).E = pull G π H := by
    show (pull G π H).filter (· ∈ G.E) = pull G π H
    exact Finset.filter_true_of_mem fun e he => (Finset.mem_filter.1 he).1
  refine ⟨pull G π H, _, rfl, rfl, hlt, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ G.V := hu
    rw [deg_pull G π H hsp.2 u hu']
    refine hb _ ?_
    rw [hsp.1]
    simp only [padGraph, lab, dif_pos hu', Finset.mem_Icc]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), (π ⟨u, hu'⟩).isLt⟩
  · intro hG
    have := hid (pad_bounded G π D (Nat.cast_nonneg _) hG)
    refine Finset.filter_true_of_mem fun e he => ?_
    rw [this]
    exact Finset.mem_image_of_mem _ he
  · intro e he hne
    have hne' : Sym2.map (lab π) e ∉ H.E := fun h => by
      apply hne
      rw [hE]
      exact Finset.mem_filter.2 ⟨he, h⟩
    obtain ⟨x, hx, hdx⟩ := hep _ (Finset.mem_image_of_mem _ he) hne'
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
    refine ⟨a, ha, ?_⟩
    rw [deg_pull G π H hsp.2 a (G.edge_subset e he a ha)]
    exact hdx

/-! ### The size estimate -/

lemma size_ae (εs δs : ℝ) (n : ℕ) :
    ∀ᵐ s ∂(sizeEstimateLaw εs δs n), ∃ z ∈ Finset.Icc (-(sizeB εs δs : ℤ)) (sizeB εs δs),
      s = (n : ℤ) + sizeB εs δs + z := by
  rw [ae_iff]
  unfold sizeEstimateLaw truncDiscreteLaplace
  rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet,
    Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem, smul_zero]
  intro h
  exact h ⟨z, hz, rfl⟩

lemma size_prob (εs δs : ℝ) (n : ℕ) : IsProbabilityMeasure (sizeEstimateLaw εs δs n) := by
  have : IsProbabilityMeasure (truncDiscreteLaplace εs (sizeB εs δs)) := by
    constructor
    unfold truncDiscreteLaplace
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    set S := Finset.Icc (-(sizeB εs δs : ℤ)) (sizeB εs δs) with hS
    set W := ∑ w ∈ S, Real.exp (-εs * |(w : ℝ)|) with hW
    have hWpos : 0 < W := Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨0, by rw [hS, Finset.mem_Icc]; omega⟩
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (Real.exp_pos _).le hWpos.le),
      ← Finset.sum_div, ← hW, div_self hWpos.ne', ENNReal.ofReal_one]
  unfold sizeEstimateLaw
  exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

/-- The support facts about the released size `N = max 1 s`. -/
lemma size_N (ε δ : ℝ) (n : ℕ) :
    ∀ᵐ s ∂(sizeEstimateLaw (ε / 2) (δ / 2) n), 1 ≤ (max 1 s).toNat ∧ n ≤ (max 1 s).toNat ∧
      (max 1 s).toNat ≤ max 1 (n + 2 * sizeB (ε / 2) (δ / 2)) := by
  filter_upwards [size_ae (ε / 2) (δ / 2) n] with s ⟨z, hz, h⟩
  rw [Finset.mem_Icc] at hz
  omega

lemma ideal_apply (F : ℕ → Graph → Graph) (D : ℕ) (ε δ : ℝ) (G : Graph) (O : Set ReleaseOutput) :
    idealRelease F D ε δ G O = ∫⁻ s, condRelease F D ε δ G (max 1 s).toNat O
      ∂(sizeEstimateLaw (ε / 2) (δ / 2) G.V.card) := by
  unfold idealRelease
  exact Measure.bind_apply trivial (measurable_of_countable _).aemeasurable

lemma ideal_prob (F : ℕ → Graph → Graph) (D : ℕ) (ε δ : ℝ) (G : Graph)
    (hD : 1 ≤ D) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsProbabilityMeasure (idealRelease F D ε δ G) := by
  constructor
  have := size_prob (ε / 2) (δ / 2) G.V.card
  rw [ideal_apply]
  have h : ∀ᵐ s ∂(sizeEstimateLaw (ε / 2) (δ / 2) G.V.card),
      condRelease F D ε δ G (max 1 s).toNat Set.univ = 1 := by
    filter_upwards [size_N ε δ G.V.card] with s hs
    have := cond_prob F D ε δ G _ hD hε hδ0 hδ1 hs.1 hs.2.1
    exact measure_univ
  rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

lemma ideal_ae (F : ℕ → Graph → Graph) (hF : ∀ Dh : ℕ, IsFallbackRule (Dh : ℝ) (F Dh))
    (D : ℕ) (ε δ : ℝ) (G : Graph) (hD : 1 ≤ D) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ o ∂(idealRelease F D ε δ G), ∃ N : ℕ, 1 ≤ N ∧
      N ≤ max 1 (G.V.card + 2 * sizeB (ε / 2) (δ / 2)) ∧ Good1 D G (dHat D ε δ N) o := by
  rw [ae_iff, ideal_apply]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [size_N ε δ G.V.card] with s hs
  refine measure_mono_null (fun o ho => ?_) (cond_ae F hF D ε δ G _ hD hε hδ0 hδ1 hs.1)
  exact fun h => ho ⟨_, hs.1, hs.2.2, h⟩

/-! ### Privacy -/

lemma average {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : β → α) (k : ℕ) (hk : k ≠ 0) (hfib : ∀ a, (Finset.univ.filter fun b => f b = a).card = k)
    (h : α → ℝ≥0∞) :
    ∑ b, (Fintype.card β : ℝ≥0∞)⁻¹ * h (f b) = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * h a := by
  have hsum : ∀ g : α → ℝ≥0∞, ∑ b, g (f b) = (k : ℝ≥0∞) * ∑ a, g a := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g a) (fun b hb => by
      rw [(Finset.mem_filter.1 hb).2]), Finset.sum_const, hfib, nsmul_eq_mul]
  have hc : (Fintype.card β : ℝ≥0∞) = (k : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞) := by
    have := hsum (fun _ => 1)
    simpa using this
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hkt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum h, hc,
    ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt)]
  calc (k : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * ∑ a, h a)
      = ((k : ℝ≥0∞)⁻¹ * k) * ((Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a, h a) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hk0 hkt, one_mul]

/-- Restriction of a uniformly random injection is a uniformly random injection. -/
lemma restrict_average (V V' : Finset ℕ) (hVV : V ⊆ V') (N : ℕ) (hN : V'.card ≤ N)
    (ι : ↥V ↪ ↥V') (hι : ∀ x, (ι x : ℕ) = x) (h : (↥V ↪ Fin N) → ℝ≥0∞) :
    ∑ π' : ↥V' ↪ Fin N, (Fintype.card (↥V' ↪ Fin N) : ℝ≥0∞)⁻¹ * h (ι.trans π') =
      ∑ π : ↥V ↪ Fin N, (Fintype.card (↥V ↪ Fin N) : ℝ≥0∞)⁻¹ * h π := by
  classical
  have hmove : ∀ π₁ π₂ : ↥V ↪ Fin N, ∃ σ : Equiv.Perm (Fin N), ∀ x, σ (π₁ x) = π₂ x := by
    intro π₁ π₂
    let e : {y // y ∈ Set.range π₁} ≃ {y // y ∈ Set.range π₂} :=
      (Equiv.ofInjective π₁ π₁.injective).symm.trans (Equiv.ofInjective π₂ π₂.injective)
    refine ⟨e.extendSubtype, fun x => ?_⟩
    rw [e.extendSubtype_apply_of_mem _ ⟨x, rfl⟩]
    simp [e]
  have hle : ∀ π₁ π₂ : ↥V ↪ Fin N,
      (Finset.univ.filter fun π' : ↥V' ↪ Fin N => ι.trans π' = π₁).card ≤
        (Finset.univ.filter fun π' : ↥V' ↪ Fin N => ι.trans π' = π₂).card := by
    intro π₁ π₂
    obtain ⟨σ, hσ⟩ := hmove π₁ π₂
    refine Finset.card_le_card_of_injOn (fun π' => π'.trans σ.toEmbedding) ?_ ?_
    · intro π' hπ'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ' ⊢
      ext x : 1
      have := congrArg (fun g => g x) hπ'
      simp only [Function.Embedding.trans_apply] at this ⊢
      rw [this]
      exact hσ x
    · intro a _ b _ hab
      ext x : 1
      have := congrArg (fun g => g x) hab
      exact σ.injective this
  have hne : Nonempty (↥V' ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hN)
  obtain ⟨p⟩ := hne
  refine average (fun π' => ι.trans π')
    (Finset.univ.filter fun π' : ↥V' ↪ Fin N => ι.trans π' = ι.trans p).card ?_ ?_ h
  · exact Finset.card_ne_zero.2 ⟨p, by simp⟩
  · intro a
    exact le_antisymm (hle _ _) (hle _ _)

lemma indist_mix {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι) (c : ι → ℝ≥0∞)
    (hc : ∑ i ∈ s, c i ≤ 1) (a b : ι → ℝ≥0∞) (e d : ℝ≥0∞) (h : ∀ i ∈ s, a i ≤ e * b i + d) :
    ∑ i ∈ s, c i * a i ≤ e * ∑ i ∈ s, c i * b i + d := by
  calc ∑ i ∈ s, c i * a i ≤ ∑ i ∈ s, (e * (c i * b i) + c i * d) := by
        refine Finset.sum_le_sum fun i hi => ?_
        calc c i * a i ≤ c i * (e * b i + d) := mul_le_mul_right (h i hi) _
          _ = _ := by ring
    _ = e * ∑ i ∈ s, c i * b i + (∑ i ∈ s, c i) * d := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ ≤ e * ∑ i ∈ s, c i * b i + d := by
        refine add_le_add le_rfl ?_
        calc (∑ i ∈ s, c i) * d ≤ 1 * d := mul_le_mul_left hc _
          _ = d := one_mul _

lemma cond_indist (F : ℕ → Graph → Graph) (hF : ∀ Dh : ℕ, IsFallbackRule (Dh : ℝ) (F Dh))
    (D : ℕ) (ε δ : ℝ) (G G' : Graph) (v : ℕ) (N : ℕ)
    (hD : 1 ≤ D) (hε : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hadd : AddsNode G G' v) (hN : 1 ≤ N) (hV : G'.V.card ≤ N) :
    PFRelease.Indist (condRelease F D ε δ G N)
      ((condRelease F D ε δ G' N).map (releaseDeleteVertex v)) (ε / 2) (δ / 2) := by
  obtain ⟨hv, hV', hdel⟩ := hadd
  have hsub : G.V ⊆ G'.V := by rw [hV']; exact Finset.subset_insert _ _
  have hvG' : v ∈ G'.V := by rw [hV']; exact Finset.mem_insert_self _ _
  let ι : ↥G.V ↪ ↥G'.V := ⟨fun x => ⟨x.1, hsub x.2⟩, fun a b h =>
    Subtype.ext (Subtype.mk.injEq _ _ _ _ ▸ h)⟩
  have hGE : G.E = G'.E.filter (fun e => v ∉ e) := by
    have := congrArg Graph.E hdel
    exact this.symm
  set Dh := dHat D ε δ N with hDh
  set t := epsT D ε δ N with ht
  have htpos : 0 < t := epsT_pos D ε δ N hD hε hδ0 hδ1 hN
  have hlt : D < Dh := D_lt D ε δ N hD hε hδ0 hδ1 hN
  obtain ⟨hgap, hstab⟩ := gap_stab D ε δ N hD hε hε1 hδ0 hδ1 hN
  rw [← hDh, ← ht] at hgap hstab
  have hst := NodeStableProj.Main.lemma_3_3_stability 24 (by norm_num) acc24 D Dh t
    (by omega) hlt htpos (F Dh) (hF Dh) (δ / 2) (by linarith) (by linarith) N hgap
    (by linarith)
  intro O _
  -- the two mixtures
  let val : (↥G.V ↪ Fin N) → Graph → ReleaseOutput := fun π H => releaseVal (pull G π H) Dh
  let a : (↥G.V ↪ Fin N) → ℝ≥0∞ := fun π =>
    alg1Law D Dh t (F Dh) (padGraph G π) (val π ⁻¹' O)
  let b : (↥G'.V ↪ Fin N) → ℝ≥0∞ := fun π' =>
    alg1Law D Dh t (F Dh) (padGraph G' π')
      ((fun H => releaseDeleteVertex v (releaseVal (pull G' π' H) Dh)) ⁻¹' O)
  have hA : condRelease F D ε δ G N O =
      ∑ π' : ↥G'.V ↪ Fin N, (Fintype.card (↥G'.V ↪ Fin N) : ℝ≥0∞)⁻¹ * a (ι.trans π') := by
    rw [sum_apply_eq]
    exact (restrict_average G.V G'.V hsub N hV ι (fun _ => rfl) a).symm
  have hB : (condRelease F D ε δ G' N).map (releaseDeleteVertex v) O =
      ∑ π' : ↥G'.V ↪ Fin N, (Fintype.card (↥G'.V ↪ Fin N) : ℝ≥0∞)⁻¹ * b π' := by
    rw [Measure.map_apply (rmeas v) (rall O), sum_apply_eq]
    rfl
  have hweights : ∑ _π' : ↥G'.V ↪ Fin N, (Fintype.card (↥G'.V ↪ Fin N) : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_le_one _
  have key : ∀ π' : ↥G'.V ↪ Fin N,
      a (ι.trans π') ≤ ENNReal.ofReal (Real.exp (ε / 2)) * b π' + ENNReal.ofReal (δ / 2) ∧
      b π' ≤ ENNReal.ofReal (Real.exp (ε / 2)) * a (ι.trans π') + ENNReal.ofReal (δ / 2) := by
    intro π'
    set π := ι.trans π' with hπ
    set w := lab π' v with hw
    have hlab : ∀ x ∈ G.V, lab π x = lab π' x := by
      intro x hx
      simp only [lab, dif_pos hx, dif_pos (hsub hx)]
      rfl
    have hmap : ∀ e ∈ G.E, Sym2.map (lab π) e = Sym2.map (lab π') e := fun e he =>
      Sym2.map_congr fun x hx => hlab x (G.edge_subset e he x hx)
    have hwmem : ∀ e ∈ G'.E, (w ∈ Sym2.map (lab π') e ↔ v ∈ e) := by
      intro e he
      constructor
      · exact mem_of_map G' π' he hvG'
      · exact fun h => Sym2.mem_map.2 ⟨v, h, rfl⟩
    have hGsub : ∀ e ∈ G.E, e ∈ G'.E ∧ v ∉ e := by
      intro e he
      rw [hGE, Finset.mem_filter] at he
      exact he
    have hwG : ∀ e ∈ G.E, w ∉ Sym2.map (lab π) e := by
      intro e he h
      rw [hmap e he] at h
      exact (hGsub e he).2 ((hwmem e (hGsub e he).1).1 h)
    have hwIcc : w ∈ Finset.Icc 1 N := by
      rw [hw]
      simp only [lab, dif_pos hvG', Finset.mem_Icc]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), (π' ⟨v, hvG'⟩).isLt⟩
    have hEpad : (padGraph G π).E = (padGraph G' π').E.filter (fun f => w ∉ f) := by
      ext f
      simp only [padGraph, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨⟨e, (hGsub e he).1, (hmap e he).symm⟩, hwG e he⟩
      · rintro ⟨⟨e, he, rfl⟩, hwf⟩
        have heG : e ∈ G.E := by
          rw [hGE, Finset.mem_filter]
          exact ⟨he, fun h => hwf ((hwmem e he).2 h)⟩
        exact ⟨e, heG, hmap e heG⟩
    have hEw : (padGraph G π).E.filter (fun f => w ∉ f) = (padGraph G π).E := by
      refine Finset.filter_true_of_mem fun f hf => ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
      exact hwG e he
    have hfix : FixedVertexNeighbors (padGraph G π) (padGraph G' π') w := by
      refine ⟨rfl, hwIcc, ?_, Or.inl ?_⟩
      · ext1
        · rfl
        · show (padGraph G π).E.filter (fun f => w ∉ f) =
            (padGraph G' π').E.filter (fun f => w ∉ f)
          rw [hEw, hEpad]
      · unfold Graph.deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f hf
        rw [hEpad, Finset.mem_filter] at hf
        exact hf.2
    have hnn : (padGraph G π).IsNNode N := by
      show (Finset.Icc 1 N).card = N
      simp
    have h := hst (padGraph G π) (padGraph G' π') w hnn hfix
    let g : Graph → ReleaseOutput := fun K => releaseVal (pull G π K) Dh
    have e1 : ∀ H : Graph, g (H.deleteVertex w) = val π H := by
      intro H
      have : pull G π (H.deleteVertex w) = pull G π H := by
        refine Finset.filter_congr fun e he => ?_
        show Sym2.map (lab π) e ∈ H.E.filter (fun f => w ∉ f) ↔ _
        rw [Finset.mem_filter]
        exact and_iff_left (hwG e he)
      simp only [g, val, this]
    have e2 : ∀ H : Graph, g (H.deleteVertex w) =
        releaseDeleteVertex v (releaseVal (pull G' π' H) Dh) := by
      intro H
      have : pull G π (H.deleteVertex w) = deleteVertexEdges (pull G' π' H) v := by
        ext e
        simp only [pull, deleteVertexEdges, Finset.mem_filter]
        show (e ∈ G.E ∧ Sym2.map (lab π) e ∈ H.E.filter (fun f => w ∉ f)) ↔ _
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨he, h1, _⟩
          rw [hmap e he] at h1
          exact ⟨⟨(hGsub e he).1, h1⟩, (hGsub e he).2⟩
        · rintro ⟨⟨he, h1⟩, h2⟩
          have heG : e ∈ G.E := by rw [hGE, Finset.mem_filter]; exact ⟨he, h2⟩
          refine ⟨heG, ?_, hwG e heG⟩
          rwa [hmap e heG]
      simp only [g, this]
      rfl
    have hg := h (g ⁻¹' O) trivial
    have m1 : ∀ μ : Measure Graph, (μ.map (fun H => H.deleteVertex w)) (g ⁻¹' O) =
        μ ((fun H => g (H.deleteVertex w)) ⁻¹' O) := fun μ => by
      rw [Measure.map_apply (gmeas _) (gall _)]
      rfl
    rw [m1, m1] at hg
    have s1 : (fun H => g (H.deleteVertex w)) ⁻¹' O = val π ⁻¹' O := by
      ext H; simp only [Set.mem_preimage, e1]
    have s2 : (fun H => g (H.deleteVertex w)) ⁻¹' O =
        (fun H => releaseDeleteVertex v (releaseVal (pull G' π' H) Dh)) ⁻¹' O := by
      ext H; simp only [Set.mem_preimage, e2]
    have hexp : ENNReal.ofReal (Real.exp (stabEps Dh t (δ / 2))) ≤
        ENNReal.ofReal (Real.exp (ε / 2)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hstab)
    have a1 : (alg1Law D Dh t (F Dh) (padGraph G π)) ((fun H => g (H.deleteVertex w)) ⁻¹' O) =
        a π := by rw [s1]
    have b1 : (alg1Law D Dh t (F Dh) (padGraph G' π')) ((fun H => g (H.deleteVertex w)) ⁻¹' O) =
        b π' := by rw [s2]
    rw [a1, b1] at hg
    exact ⟨hg.1.trans (add_le_add (mul_le_mul_left hexp _) le_rfl),
      hg.2.trans (add_le_add (mul_le_mul_left hexp _) le_rfl)⟩
  rw [hA, hB]
  exact ⟨indist_mix (Ω := ℕ) _ _ hweights _ _ _ _ fun π' _ => (key π').1,
    indist_mix (Ω := ℕ) _ _ hweights _ _ _ _ fun π' _ => (key π').2⟩

lemma ideal_indist (F : ℕ → Graph → Graph) (hF : ∀ Dh : ℕ, IsFallbackRule (Dh : ℝ) (F Dh))
    (D : ℕ) (ε δ : ℝ) (G G' : Graph) (v : ℕ)
    (hD : 1 ≤ D) (hε : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hadd : AddsNode G G' v) :
    PFRelease.Indist (idealRelease F D ε δ G)
      ((idealRelease F D ε δ G').map (releaseDeleteVertex v)) ε δ := by
  have hcard : G'.V.card = G.V.card + 1 := by
    rw [hadd.2.1, Finset.card_insert_of_notMem hadd.1]
  set n := G.V.card with hn
  set μ := sizeEstimateLaw (ε / 2) (δ / 2) n with hμ
  set μ' := sizeEstimateLaw (ε / 2) (δ / 2) (n + 1) with hμ'
  have : IsProbabilityMeasure μ := size_prob _ _ _
  have : IsProbabilityMeasure μ' := size_prob _ _ _
  have hI : PFRelease.Indist μ μ' (ε / 2) (δ / 2) :=
    (NodeStableProj.Main.app_C_size_estimate (ε / 2) (δ / 2) (by linarith) (by linarith)
      (by linarith) n).2.2
  let N : ℤ → ℕ := fun s => (max 1 s).toNat
  have hN : ∀ s, 1 ≤ N s := fun s => by simp only [N]; omega
  let k : ℤ → Measure ReleaseOutput := fun s =>
    if n ≤ N s then condRelease F D ε δ G (N s)
    else Measure.dirac (releaseVal ∅ 0)
  let k' : ℤ → Measure ReleaseOutput := fun s =>
    if n + 1 ≤ N s then (condRelease F D ε δ G' (N s)).map (releaseDeleteVertex v) else k s
  have hk : ∀ s, IsProbabilityMeasure (k s) := by
    intro s
    simp only [k]
    split
    · next h => exact cond_prob F D ε δ G _ hD hε hδ0 hδ1 (hN s) h
    · infer_instance
  have hk' : ∀ s, IsProbabilityMeasure (k' s) := by
    intro s
    simp only [k']
    split
    · next h =>
      have := cond_prob F D ε δ G' _ hD hε hδ0 hδ1 (hN s) (hcard ▸ h)
      exact Measure.isProbabilityMeasure_map (rmeas v).aemeasurable
    · exact hk s
  let κ : Kernel ℤ ReleaseOutput := ⟨k, measurable_of_countable _⟩
  let κ' : Kernel ℤ ReleaseOutput := ⟨k', measurable_of_countable _⟩
  have : IsMarkovKernel κ := ⟨hk⟩
  have : IsMarkovKernel κ' := ⟨hk'⟩
  have hker : ∀ s, PFRelease.Indist (κ s) (κ' s) (ε / 2) (δ / 2) := by
    intro s
    show PFRelease.Indist (k s) (k' s) _ _
    simp only [k']
    split
    · next h =>
      have h0 : n ≤ N s := by omega
      simp only [k, if_pos h0]
      exact cond_indist F hF D ε δ G G' v _ hD hε hε1 hδ0 hδ1 hadd (hN s) (hcard ▸ h)
    · intro O _
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ε / 2)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
      have : k s O ≤ ENNReal.ofReal (Real.exp (ε / 2)) * k s O + ENNReal.ofReal (δ / 2) :=
        le_add_right (le_mul_of_one_le_left' h1)
      exact ⟨this, this⟩
  have hcomp := NodeStableProj.Main.app_C_adaptive_composition μ μ' κ κ' (ε / 2) (δ / 2) (ε / 2)
    (δ / 2) (by linarith) (by linarith) hI hker
  rw [add_halves, add_halves] at hcomp
  have hsnd : ∀ (ν : Measure ℤ) [IsProbabilityMeasure ν] (η : Kernel ℤ ReleaseOutput)
      [IsMarkovKernel η] (O : Set ReleaseOutput),
      (ν ⊗ₘ η) (Prod.snd ⁻¹' O) = ∫⁻ s, η s O ∂ν := by
    intro ν _ η _ O
    have hO : MeasurableSet O := trivial
    rw [Measure.compProd_apply (measurable_snd hO)]
    rfl
  intro O _
  have h := hcomp (Prod.snd ⁻¹' O) (measurable_snd trivial)
  rw [hsnd μ κ, hsnd μ' κ'] at h
  have e1 : idealRelease F D ε δ G O = ∫⁻ s, κ s O ∂μ := by
    rw [ideal_apply]
    refine lintegral_congr_ae ?_
    filter_upwards [size_N ε δ n] with s hs
    have h0 : n ≤ N s := hs.2.1
    show _ = k s O
    simp only [k, if_pos h0]
    rfl
  have e2 : (idealRelease F D ε δ G').map (releaseDeleteVertex v) O = ∫⁻ s, κ' s O ∂μ' := by
    rw [Measure.map_apply (rmeas v) (rall O), ideal_apply, hcard]
    refine lintegral_congr_ae ?_
    filter_upwards [size_N ε δ (n + 1)] with s hs
    have h0 : n + 1 ≤ N s := hs.2.1
    show _ = k' s O
    simp only [k', if_pos h0]
    rw [Measure.map_apply (rmeas v) (rall O)]
  rw [e1, e2]
  exact h

/-! ### The bound on `D̂` -/

lemma bound_Dhat (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (n N : ℕ),
    1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 → 2 ≤ n → c / n ≤ ε → 1 ≤ N →
    N ≤ max 1 (n + 2 * sizeB (ε / 2) (δ / 2)) →
    (dHat D ε δ N : ℝ) ≤ D + C * (Real.log (n / δ) * Real.sqrt (Real.log (1 / δ)) / ε *
      Real.sqrt D + (Real.log (n / δ) * Real.sqrt (Real.log (1 / δ)) / ε) ^ 2) := by
  set A := Real.log (18 * (2 + 32 / c)) with hA
  have hA0 : 0 ≤ A := by
    refine Real.log_nonneg ?_
    have : 0 ≤ 32 / c := by positivity
    linarith
  set K := 4 * (A + 2) with hK
  refine ⟨9216 * K ^ 2 + 2, ?_⟩
  intro D ε δ n N hD hε hε1 hδ0 hδ hn hcn hN hNle
  have hδ1 : δ < 1 := by linarith
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hnδ : (n:ℝ) ≤ n / δ := by
    rw [le_div_iff₀ hδ0]
    exact mul_le_of_le_one_right (by positivity) hδ1.le
  have hx4 : 4 ≤ (n:ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hLn : 1 ≤ Real.log (n / δ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) hx4
    linarith
  have h2δ : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hLd : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2δ
  set Ln := Real.log (n / δ) with hLndef
  set Ld := Real.log (1 / δ) with hLddef
  set lam := Ln * Real.sqrt Ld / ε with hlam
  have hsLd : (0.8:ℝ) ≤ Real.sqrt Ld := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  have hlam08 : 0.8 ≤ lam := by
    rw [hlam, le_div_iff₀ hε]
    have : 1 * 0.8 ≤ Ln * Real.sqrt Ld := mul_le_mul hLn hsLd (by norm_num) (by linarith)
    linarith
  -- bound on N
  have hB : (sizeB (ε / 2) (δ / 2) : ℝ) ≤ 16 * n / (c * δ) + 1 := by
    unfold sizeB
    have h1 : 4 / (δ / 2) = 8 / δ := by field_simp; ring
    rw [h1]
    have h8 : 1 ≤ 8 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hl0 : 0 ≤ Real.log (8 / δ) := Real.log_nonneg h8
    have hl1 : Real.log (8 / δ) ≤ 8 / δ := Real.log_le_self (by positivity)
    have h2 : 1 / (ε / 2) ≤ 2 * n / c := by
      rw [one_div_div, div_le_div_iff₀ hε hc]
      rw [div_le_iff₀ (by positivity)] at hcn
      linarith
    have h3 : 1 / (ε / 2) * Real.log (8 / δ) ≤ 2 * n / c * (8 / δ) :=
      mul_le_mul h2 hl1 hl0 (by positivity)
    have h4 : 2 * (n:ℝ) / c * (8 / δ) = 16 * n / (c * δ) := by field_simp; ring
    have h5 := Nat.ceil_lt_add_one (mul_nonneg (by positivity : (0:ℝ) ≤ 1 / (ε / 2)) hl0)
    linarith
  have hNr : (N:ℝ) ≤ (2 + 32 / c) * (n / δ) := by
    have h1 : N ≤ n + 2 * sizeB (ε / 2) (δ / 2) := by omega
    have h2 : (N:ℝ) ≤ n + 2 * (sizeB (ε / 2) (δ / 2) : ℝ) := by exact_mod_cast h1
    have h3 : (2 + 32 / c) * ((n:ℝ) / δ) = 2 * (n / δ) + 2 * (16 * n / (c * δ)) := by
      field_simp; ring
    linarith
  have hlogN : Real.log (18 * N / δ) ≤ (A + 2) * Ln := by
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN
    have h1 : 18 * (N:ℝ) / δ ≤ 18 * (2 + 32 / c) * (n / δ) ^ 2 := by
      have hδn : 1 / δ ≤ n / δ := div_le_div_of_nonneg_right (by linarith) hδ0.le
      have h2 : 18 * (N:ℝ) / δ = 18 * N * (1 / δ) := by ring
      rw [h2]
      calc 18 * (N:ℝ) * (1 / δ) ≤ 18 * ((2 + 32 / c) * (n / δ)) * (n / δ) :=
            mul_le_mul (by linarith) hδn (by positivity) (by positivity)
        _ = _ := by ring
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, ← hA, ← hLndef] at h3
    have h4 : A * 1 ≤ A * Ln := mul_le_mul_of_nonneg_left hLn hA0
    push_cast at h3
    linarith
  have hlog6 : Real.sqrt (Real.log (6 / δ)) ≤ 2 * Real.sqrt Ld := by
    have h1 : Real.log (6 / δ) ≤ 4 * Ld := by
      have h2 : Real.log (6 / δ) = Real.log 6 + Ld := by
        rw [hLddef, show (6:ℝ) / δ = 6 * (1 / δ) by ring,
          Real.log_mul (by norm_num) (by positivity)]
      have h3 : Real.log 6 ≤ 3 * Real.log 2 := by
        have : Real.log 6 ≤ Real.log (2 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
        rwa [Real.log_pow] at this
      linarith
    have h4 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h4
  have hlN : lamN ε δ N ≤ K * lam := by
    have h1 : Real.log (18 * N / δ) * Real.sqrt (Real.log (6 / δ)) ≤
        ((A + 2) * Ln) * (2 * Real.sqrt Ld) :=
      mul_le_mul hlogN hlog6 (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (by linarith))
    unfold lamN
    have h2 : K * lam = ((A + 2) * Ln) * (2 * Real.sqrt Ld) / (ε / 2) := by
      rw [hK, hlam]; field_simp; ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hlN0 := lam_pos ε δ N hε hδ0 hδ1 hN
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hsD : 1 ≤ Real.sqrt D := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hDr
  set S := lam * Real.sqrt D + lam ^ 2 with hS
  have hS1 : 1 ≤ 2 * S := by
    have h1 : 0.8 * 1 ≤ lam * Real.sqrt D := mul_le_mul hlam08 hsD (by norm_num) (by linarith)
    have h2 := sq_nonneg lam
    linarith
  have hmain : lamN ε δ N * Real.sqrt D + lamN ε δ N ^ 2 ≤ K ^ 2 * S := by
    have hlam0 : 0 ≤ lam := by linarith
    have h1 : lamN ε δ N * Real.sqrt D ≤ K ^ 2 * (lam * Real.sqrt D) := by
      have hKK : K ≤ K ^ 2 := le_self_pow₀ hK1 two_ne_zero
      calc lamN ε δ N * Real.sqrt D ≤ (K * lam) * Real.sqrt D :=
            mul_le_mul_of_nonneg_right hlN (Real.sqrt_nonneg _)
        _ = K * (lam * Real.sqrt D) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKK (mul_nonneg hlam0 (Real.sqrt_nonneg _))
    have h2 : lamN ε δ N ^ 2 ≤ K ^ 2 * lam ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlN0.le hlN 2
    rw [hS, mul_add]
    exact add_le_add h1 h2
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 9216 * (lamN ε δ N * Real.sqrt D + lamN ε δ N ^ 2) by
      have := mul_nonneg hlN0.le (Real.sqrt_nonneg D)
      positivity)
  unfold dHat
  push_cast
  linarith

/-! ### Theorem 3.5 from the program statement -/

theorem chk_theorem_3_5_of_program (hprog : ProgramStatement) :
    ∃ P : Program, Admissible P ∧
      (∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        IsProbabilityMeasure (releaseProgramLaw P D ε δ vs es) ∧
        ∀ᵐ o ∂(releaseProgramLaw P D ε δ vs es), ∃ (E : Finset (Sym2 ℕ)) (Dhat : ℕ),
          o = some (E, Dhat) ∧ D < Dhat ∧ E ⊆ G.E ∧ (G.withEdges E).Bounded Dhat ∧
          (G.Bounded D → E = G.E) ∧ G.EdgePreserving D (G.withEdges E)) ∧
      (∀ (D : ℕ) (ε δ : ℝ) (G G' : Graph) (vstar : ℕ) (vs vs' : List ℕ)
        (es es' : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → AddsNode G G' vstar →
        IsEncoding G vs es → IsEncoding G' vs' es' →
        PFRelease.Indist (releaseProgramLaw P D ε δ vs es)
          ((releaseProgramLaw P D ε δ vs' es').map (releaseDeleteVertex vstar))
          ε δ) ∧
      (∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ)
        (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        2 ≤ G.V.card → δ ≤ 1 / 2 → c / G.V.card ≤ ε →
        ∀ᵐ o ∂(releaseProgramLaw P D ε δ vs es), ∃ (E : Finset (Sym2 ℕ)) (Dhat : ℕ),
          o = some (E, Dhat) ∧
          (Dhat : ℝ) ≤ D + C * (Real.log (G.V.card / δ) * Real.sqrt (Real.log (1 / δ)) / ε *
              Real.sqrt D + (Real.log (G.V.card / δ) * Real.sqrt (Real.log (1 / δ)) / ε) ^ 2)) ∧
      (∀ c c' : ℝ, 0 < c → 0 < c' → ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ)
        (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        2 ≤ G.V.card → 2 ≤ G.E.card → (G.V.card : ℝ) ≤ c' * G.E.card →
        δ ≤ 1 / 2 → c / G.V.card ≤ ε →
        HaltsWithin P (releaseInit D ε δ vs es)
          (C * G.E.card * Real.log (G.V.card / δ))) := by
  obtain ⟨P, hP, ⟨F, hF, hlaw⟩, htime⟩ := hprog
  refine ⟨P, hP, ?_, ?_, ?_, htime⟩
  · intro D ε δ G vs es hD hε hε1 hδ0 hδ1 henc
    rw [hlaw D ε δ G vs es hD hε hε1 hδ0 hδ1 henc]
    refine ⟨ideal_prob F D ε δ G hD hε hδ0 hδ1, ?_⟩
    filter_upwards [ideal_ae F hF D ε δ G hD hε hδ0 hδ1] with o ho
    obtain ⟨N, _, _, E, Dh, h1, _, h3⟩ := ho
    exact ⟨E, Dh, h1, h3⟩
  · intro D ε δ G G' v vs vs' es es' hD hε hε1 hδ0 hδ1 hadd henc henc'
    rw [hlaw D ε δ G vs es hD hε hε1 hδ0 hδ1 henc,
      hlaw D ε δ G' vs' es' hD hε hε1 hδ0 hδ1 henc']
    exact ideal_indist F hF D ε δ G G' v hD hε hε1 hδ0 hδ1 hadd
  · intro c hc
    obtain ⟨C, hC⟩ := bound_Dhat c hc
    refine ⟨C, fun D ε δ G vs es hD hε hε1 hδ0 hδ1 henc hn hδ hcn => ?_⟩
    rw [hlaw D ε δ G vs es hD hε hε1 hδ0 hδ1 henc]
    filter_upwards [ideal_ae F hF D ε δ G hD hε hδ0 hδ1] with o ho
    obtain ⟨N, hN, hNle, E, Dh, h1, h2, _⟩ := ho
    refine ⟨E, Dh, h1, ?_⟩
    rw [h2]
    exact hC D ε δ _ N hD hε hε1 hδ0 hδ hn hcn hN hNle

end NodeStableProj.Dev.T35
end

section
open MeasureTheory

namespace NodeStableProj.Dev.T35
open NodeStableProj.Main

theorem chk_theorem_3_5 :
    ∃ P : Program, Admissible P ∧
      (∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        IsProbabilityMeasure (releaseProgramLaw P D ε δ vs es) ∧
        ∀ᵐ o ∂(releaseProgramLaw P D ε δ vs es), ∃ (E : Finset (Sym2 ℕ)) (Dhat : ℕ),
          o = some (E, Dhat) ∧ D < Dhat ∧ E ⊆ G.E ∧ (G.withEdges E).Bounded Dhat ∧
          (G.Bounded D → E = G.E) ∧ G.EdgePreserving D (G.withEdges E)) ∧
      (∀ (D : ℕ) (ε δ : ℝ) (G G' : Graph) (vstar : ℕ) (vs vs' : List ℕ)
        (es es' : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → AddsNode G G' vstar →
        IsEncoding G vs es → IsEncoding G' vs' es' →
        PFRelease.Indist (releaseProgramLaw P D ε δ vs es)
          ((releaseProgramLaw P D ε δ vs' es').map (releaseDeleteVertex vstar))
          ε δ) ∧
      (∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ)
        (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        2 ≤ G.V.card → δ ≤ 1 / 2 → c / G.V.card ≤ ε →
        ∀ᵐ o ∂(releaseProgramLaw P D ε δ vs es), ∃ (E : Finset (Sym2 ℕ)) (Dhat : ℕ),
          o = some (E, Dhat) ∧
          (Dhat : ℝ) ≤ D + C * (Real.log (G.V.card / δ) * Real.sqrt (Real.log (1 / δ)) / ε *
              Real.sqrt D + (Real.log (G.V.card / δ) * Real.sqrt (Real.log (1 / δ)) / ε) ^ 2)) ∧
      (∀ c c' : ℝ, 0 < c → 0 < c' → ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ)
        (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        2 ≤ G.V.card → 2 ≤ G.E.card → (G.V.card : ℝ) ≤ c' * G.E.card →
        δ ≤ 1 / 2 → c / G.V.card ≤ ε →
        HaltsWithin P (releaseInit D ε δ vs es)
          (C * G.E.card * Real.log (G.V.card / δ)))  :=
  chk_theorem_3_5_of_program NodeStableProj.Main.theorem_3_5_program

end NodeStableProj.Dev.T35
end

theorem solution : type_of% @NodeStableProj.Dev.T35.chk_theorem_3_5 := @NodeStableProj.Dev.T35.chk_theorem_3_5
