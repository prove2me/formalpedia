-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_4_5_M
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:08:46.125617+00:00
-- url     : https://prove2.me/submissions/eafe71d0-578a-4179-8484-188a8382c705

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath
import Theorems.hex_3b.hex_43.Thm_RandomIsetThreshold_Degree_claim_4_7
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
variable {n r : ℕ}
lemma bern_false (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p:ℝ)) := by
  simp only [ProbabilityTheory.bernoulliMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton false)]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true,
    Set.indicator_of_notMem, smul_zero, zero_add]
  rw [ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.ofReal, ENNReal.coe_inj]
  ext
  simp only [unitInterval.toNNReal, unitInterval.coe_symm_eq, Real.coe_toNNReal _ (sub_nonneg.2 p.2.2)]
  rfl
def lastMask (y : ℕ → Cube n r) (e : Edge n r) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if y (i + 1) e then i + 1 else lastMask y e i
lemma pathGraph_apply (z : PathSample n r) (e : Edge n r) :
    ∀ i, pathGraph z i e = z.1 (lastMask z.2 e i) e
  | 0 => rfl
  | i + 1 => by
    simp only [pathGraph, resample, lastMask]
    split_ifs with h
    · rfl
    · exact pathGraph_apply z e i
lemma pathGraph_congr (z z' : PathSample n r) :
    ∀ i, (∀ j ≤ i, z.1 j = z'.1 j ∧ z.2 j = z'.2 j) → pathGraph z i = pathGraph z' i
  | 0, h => by simp only [pathGraph]; exact (h 0 le_rfl).1
  | i + 1, h => by
    simp only [pathGraph]
    rw [pathGraph_congr z z' i (fun j hj => h j (by omega)), (h (i+1) le_rfl).1, (h (i+1) le_rfl).2]
lemma measurable_pathGraph (i : ℕ) : Measurable (fun z : PathSample n r => pathGraph z i) := by
  classical
  let R : PathSample n r → ((Finset.range (i+1)) → Cube n r) × ((Finset.range (i+1)) → Cube n r) :=
    fun z => ((Finset.range (i+1)).restrict z.1, (Finset.range (i+1)).restrict z.2)
  have hR : Measurable R := by
    refine Measurable.prodMk ?_ ?_
    · exact (Finset.measurable_restrict _).comp measurable_fst
    · exact (Finset.measurable_restrict _).comp measurable_snd
  let ext : ((Finset.range (i+1)) → Cube n r) → ℕ → Cube n r :=
    fun a j => if h : j ∈ Finset.range (i+1) then a ⟨j, h⟩ else fun _ => false
  let Φ : ((Finset.range (i+1)) → Cube n r) × ((Finset.range (i+1)) → Cube n r) → Cube n r :=
    fun w => pathGraph (ext w.1, ext w.2) i
  have hΦ : Measurable Φ := Measurable.of_discrete
  have : (fun z : PathSample n r => pathGraph z i) = Φ ∘ R := by
    funext z
    simp only [Function.comp, Φ, R]
    apply pathGraph_congr
    intro j hj
    have hj' : j ∈ Finset.range (i+1) := Finset.mem_range.2 (by omega)
    simp only [ext, Finset.restrict, dif_pos hj']
    exact ⟨trivial, trivial⟩
  rw [this]; exact hΦ.comp hR
lemma graphLaw_allFalse (p : unitInterval) (E : Finset (Edge n r)) :
    graphLaw n r p {g | ∀ e ∈ E, g e = false} = ENNReal.ofReal (1 - (p:ℝ)) ^ E.card := by
  classical
  have hset : {g : Cube n r | ∀ e ∈ E, g e = false} =
      Set.univ.pi (fun e => if e ∈ E then ({false} : Set Bool) else Set.univ) := by
    ext g; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h e; split_ifs with he
      · exact h e he
      · trivial
    · intro h e he; have := h e; rw [if_pos he] at this; exact this
  rw [hset, graphLaw, Measure.pi_pi]
  rw [show (∏ i : Edge n r, (ProbabilityTheory.bernoulliMeasure true false p)
      (if i ∈ E then ({false} : Set Bool) else Set.univ)) =
      ∏ i : Edge n r, (if i ∈ E then ENNReal.ofReal (1 - (p:ℝ)) else 1) from ?_]
  · rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · refine Finset.prod_congr rfl (fun e _ => ?_)
    split_ifs
    · exact bern_false p
    · exact measure_univ
theorem pathLaw_edges_absent (p τ : unitInterval) (E : Finset (Edge n r)) (t : Edge n r → ℕ) :
    pathLaw n r p τ {z | ∀ e ∈ E, pathGraph z (t e) e = false} =
      ENNReal.ofReal (1 - (p:ℝ)) ^ E.card := by
  classical
  have hmeas : MeasurableSet {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false} := by
    have : {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false} =
        ⋂ e ∈ E, (fun z => pathGraph z (t e)) ⁻¹' {g | g e = false} := by
      ext z; simp
    rw [this]
    exact Finset.measurableSet_biInter _ (fun e _ =>
      (measurable_pathGraph (t e)) MeasurableSet.of_discrete)
  rw [pathLaw, Measure.prod_apply_symm hmeas]
  have key : ∀ y : ℕ → Cube n r,
      Measure.infinitePi (fun _ : ℕ => graphLaw n r p)
        ((fun x => (x, y)) ⁻¹' {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false}) =
      ENNReal.ofReal (1 - (p:ℝ)) ^ E.card := by
    intro y
    let σ : Edge n r → ℕ := fun e => lastMask y e (t e)
    let J : Finset ℕ := E.image σ
    have hset : ((fun x => (x, y)) ⁻¹' {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false}) =
        (J : Set ℕ).pi (fun j => {g : Cube n r | ∀ e ∈ E.filter (fun e => σ e = j), g e = false}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_setOf_eq, pathGraph_apply, Set.mem_pi, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter, J]
      constructor
      · rintro h j ⟨e0, -, -⟩ e ⟨he, hj⟩
        rw [← hj]; exact h e he
      · intro h e he
        exact h (σ e) ⟨e, he, rfl⟩ e ⟨he, rfl⟩
    rw [hset, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    simp_rw [graphLaw_allFalse]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.card_eq_sum_card_fiberwise]
    intro e he; exact Finset.mem_coe.2 (Finset.mem_image_of_mem σ he)
  simp_rw [key]
  simp
theorem section_le_of_subset {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval) (κ : ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set (PathSample n r × Ω))
    (S : Set (PathSample n r)) (hAS : ∀ z ∈ A, z.1 ∈ S) (x : ℝ) (hx : 0 ≤ x)
    (hS : ensembleLaw n r p κ S ≤ ENNReal.ofReal x) :
    sectionProbability (n := n) (r := r) p κ μ A ≤ x := by
  unfold sectionProbability
  rw [measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal hx
  calc ((ensembleLaw n r p κ).prod μ) A ≤ ((ensembleLaw n r p κ).prod μ) (S ×ˢ Set.univ) :=
        measure_mono (fun z hz => ⟨hAS z hz, trivial⟩)
    _ = ensembleLaw n r p κ S := by rw [Measure.prod_prod]; simp
    _ ≤ _ := hS
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
lemma pow29 : ∀ k : ℕ, ((k:ℝ) + 2) * ((k:ℝ) + 4) + 1/10 ≤ (29/10 : ℝ) ^ (k + 2)
  | 0 => by norm_num
  | k + 1 => by
    have ih := pow29 k
    push_cast
    rw [pow_succ]
    nlinarith
lemma core44 (k : ℕ) (ℓ lb L : ℝ) (hℓ : 0 ≤ ℓ) (hL : 10 * ((k:ℝ) + 2) ≤ L)
    (hrel : L ^ (k + 1) * lb = (Nat.factorial k : ℝ) * ℓ) (N : ℕ)
    (hN1 : 3 * L ≤ N) (hN2 : (N:ℝ) ≤ 3 * L + 1) :
    (N:ℝ) * ℓ / ((k:ℝ) + 1) + ℓ * L ≤ lb * (N.choose (k + 2) : ℝ) := by
  have hLpos : 0 < L := by nlinarith
  have hkN : k + 2 ≤ N + 1 := by
    have : ((k:ℝ) + 2) ≤ N := by nlinarith
    have h2 : ((k + 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have h1 : ((N + 1 - (k + 2) : ℕ) : ℝ) ^ (k + 2) ≤
      (Nat.factorial (k + 2) : ℝ) * (N.choose (k + 2) : ℝ) := by
    have := Nat.pow_sub_le_descFactorial N (k + 2)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have hx : ((N + 1 - (k + 2) : ℕ) : ℝ) = (N:ℝ) + 1 - ((k:ℝ) + 2) := by
    rw [Nat.cast_sub hkN]; push_cast; ring
  rw [hx] at h1
  set x : ℝ := (N:ℝ) + 1 - ((k:ℝ) + 2) with hxdef
  have hx29 : 29/10 * L ≤ x := by nlinarith
  have hxpow : (29/10 * L) ^ (k + 2) ≤ x ^ (k + 2) :=
    pow_le_pow_left₀ (by nlinarith) hx29 _
  have hfac : (Nat.factorial (k + 2) : ℝ) = ((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hkf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hLk : 0 < L ^ (k + 1) := pow_pos hLpos _
  have hC : 0 ≤ (N.choose (k + 2) : ℝ) := by positivity
  have hp29 := pow29 k
  have hkey : L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L) ≤ x ^ (k + 2) := by
    have e1 : (29/10 * L) ^ (k + 2) = (29/10 : ℝ) ^ (k + 2) * (L ^ (k + 1) * L) := by
      rw [mul_pow, ← pow_succ]
    have hb : ((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L ≤
        (((k:ℝ) + 2) * ((k:ℝ) + 4) + 1/10) * L := by nlinarith
    calc L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L)
        ≤ L ^ (k + 1) * ((((k:ℝ) + 2) * ((k:ℝ) + 4) + 1/10) * L) :=
          mul_le_mul_of_nonneg_left hb hLk.le
      _ ≤ L ^ (k + 1) * ((29/10 : ℝ) ^ (k + 2) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp29 hLpos.le) hLk.le
      _ = (29/10 * L) ^ (k + 2) := by rw [e1]; ring
      _ ≤ x ^ (k + 2) := hxpow
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have goal' : ((N:ℝ) * ℓ / ((k:ℝ) + 1) + ℓ * L) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1))
      ≤ lb * (N.choose (k + 2) : ℝ) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1)) := by
    have lhs : ((N:ℝ) * ℓ / ((k:ℝ) + 1) + ℓ * L) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1))
        = (Nat.factorial k : ℝ) * ℓ * (L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L)) := by
      field_simp
    have rhs : lb * (N.choose (k + 2) : ℝ) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1))
        = (L ^ (k + 1) * lb) * ((Nat.factorial (k + 2) : ℝ) * (N.choose (k + 2) : ℝ)) := by
      rw [hfac]; ring
    rw [lhs, rhs, hrel]
    have : (Nat.factorial k : ℝ) * ℓ * (L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L))
        ≤ (Nat.factorial k : ℝ) * ℓ * x ^ (k + 2) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    calc _ ≤ (Nat.factorial k : ℝ) * ℓ * x ^ (k + 2) := this
      _ ≤ (Nat.factorial k : ℝ) * ℓ * ((Nat.factorial (k + 2) : ℝ) * (N.choose (k + 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  exact le_of_mul_le_mul_right goal' (by positivity)
lemma choose_le_exp (n N : ℕ) (hN : 0 < N) :
    (n.choose N : ℝ) ≤ ((n:ℝ) * Real.exp 1 / N) ^ N := by
  have h1 : (n.choose N : ℝ) ≤ (n:ℝ) ^ N / (Nat.factorial N : ℝ) := Nat.choose_le_pow_div N n
  have h2 : (N:ℝ) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp N := Real.pow_div_factorial_le_exp _ (by positivity) N
  have hf : 0 < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have h3 : (N:ℝ) ^ N ≤ Real.exp N * (Nat.factorial N : ℝ) := by
    rwa [div_le_iff₀ hf] at h2
  calc (n.choose N : ℝ) ≤ (n:ℝ) ^ N / (Nat.factorial N : ℝ) := h1
    _ ≤ ((n:ℝ) * Real.exp 1 / N) ^ N := by
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hf (by positivity)]
      calc (n:ℝ) ^ N * (N:ℝ) ^ N ≤ (n:ℝ) ^ N * (Real.exp N * (Nat.factorial N : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
lemma regime_basic (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (d ξ : ℝ) (hd : Real.exp 1 ≤ d)
    (hn : 1 ≤ n) (hreg : Regime n r p d ξ) :
    0 < (p:ℝ) ∧ (p:ℝ) < 1 ∧ Real.exp 1 ≤ (n:ℝ) ^ (r - 1) * (p:ℝ) := by
  obtain ⟨h1, h2⟩ := hreg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) ^ (r - 1) := pow_pos hn' _
  have hd0 : 0 < d := lt_of_lt_of_le (Real.exp_pos 1) hd
  have hp0 : 0 < (p:ℝ) := lt_of_lt_of_le (div_pos hd0 hnp) h1
  refine ⟨hp0, ?_, ?_⟩
  · have : 0 < Real.rpow (n:ℝ) (-ξ) := Real.rpow_pos_of_pos hn' _
    linarith
  · rw [div_le_iff₀ hnp] at h1; linarith
lemma scale_rel (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (hp0 : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    (hℓ : 1 ≤ (n:ℝ) ^ (r - 1) * (p:ℝ)) :
    scale n r p ^ (r - 1) * (-Real.log (1 - (p:ℝ))) =
      (Nat.factorial (r - 2) : ℝ) * Real.log ((n:ℝ) ^ (r - 1) * (p:ℝ)) := by
  have hlb : 0 < -Real.log (1 - (p:ℝ)) := by
    have : Real.log (1 - (p:ℝ)) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hA : 0 ≤ (Nat.factorial (r - 2) : ℝ) * Real.log ((n:ℝ) ^ (r - 1) * (p:ℝ)) / (-Real.log (1 - (p:ℝ))) :=
    div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hℓ)) hlb.le
  have hr1 : ((r:ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  have hne : (r - 1 : ℕ) ≠ 0 := by omega
  unfold scale
  rw [show Real.rpow = (fun x y : ℝ => x ^ y) from rfl]
  simp only
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA, hr1, one_div, inv_mul_cancel₀ (by exact_mod_cast hne),
    Real.rpow_one, div_mul_cancel₀ _ hlb.ne']
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
def edgesIn {n r : ℕ} (J : Finset (Fin n)) : Finset (Edge n r) :=
  Finset.univ.filter (fun e : Edge n r => e.val ⊆ J)
lemma card_edgesIn {n r : ℕ} (J : Finset (Fin n)) : (edgesIn (r := r) J).card = J.card.choose r := by
  classical
  rw [← Finset.card_powersetCard, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext s
  simp only [edgesIn, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, Finset.mem_powersetCard]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨he, e.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨s, h2⟩, h1, rfl⟩
lemma np_rpow (n r : ℕ) (hr : 2 ≤ r) (p : ℝ) (hp : 0 < p) (hn : 1 ≤ n) :
    (n:ℝ) * Real.rpow p (1 / ((r:ℝ) - 1)) =
      Real.exp (Real.log ((n:ℝ) ^ (r - 1) * p) / ((r:ℝ) - 1)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr1 : ((r:ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
  have hne : (r - 1 : ℕ) ≠ 0 := by omega
  have hpos : 0 < (n:ℝ) ^ (r - 1) * p := mul_pos (pow_pos hn' _) hp
  rw [show Real.log ((n:ℝ) ^ (r - 1) * p) / ((r:ℝ) - 1) =
    Real.log ((n:ℝ) ^ (r - 1) * p) * (1 / ((r:ℝ) - 1)) by ring, ← Real.rpow_def_of_pos hpos]
  rw [show Real.rpow = (fun x y : ℝ => x ^ y) from rfl]
  simp only
  rw [Real.mul_rpow (by positivity) hp.le, hr1, one_div, Real.pow_rpow_inv_natCast hn'.le hne]
lemma term44 (n r : ℕ) (hr : 2 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ n)
    (L : ℝ) (hrel : L ^ (r - 1) * (-Real.log (1 - p)) =
      (Nat.factorial (r - 2) : ℝ) * Real.log ((n:ℝ) ^ (r - 1) * p))
    (hℓ : 0 ≤ Real.log ((n:ℝ) ^ (r - 1) * p))
    (hL1 : 10 * (r:ℝ) ≤ L) (hL2 : Real.exp 1 ≤ L * Real.rpow p (1 / ((r:ℝ) - 1)))
    (N : ℕ) (hN1 : 3 * L ≤ N) (hN2 : (N:ℝ) ≤ 3 * L + 1) :
    (n.choose N : ℝ) * (1 - p) ^ (N.choose r) ≤
      Real.exp (-Real.log ((n:ℝ) ^ (r - 1) * p) * L) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  set ℓ := Real.log ((n:ℝ) ^ (k + 2 - 1) * p) with hℓdef
  set lb := -Real.log (1 - p) with hlbdef
  set c := Real.rpow p (1 / (((k + 2 : ℕ) : ℝ) - 1)) with hcdef
  have hLpos : 0 < L := by have : (0:ℝ) ≤ k := by positivity
                           push_cast at hL1; linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hrel' : L ^ (k + 1) * lb = (Nat.factorial k : ℝ) * ℓ := by
    have := hrel; simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at this
    simpa [hℓdef, show k + 2 - 1 = k + 1 by omega] using this
  have hcore := core44 k ℓ lb L hℓ (by push_cast at hL1; linarith) hrel' N hN1 hN2
  have hch := choose_le_exp n N hN0
  have hnc : (n:ℝ) * c = Real.exp (ℓ / (((k + 2 : ℕ) : ℝ) - 1)) := np_rpow n (k + 2) hr p hp0 hn
  have hcpos : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hbase : (n:ℝ) * Real.exp 1 / N ≤ Real.exp (ℓ / (((k + 2 : ℕ) : ℝ) - 1)) := by
    rw [← hnc, div_le_iff₀ hNpos]
    have : Real.exp 1 ≤ c * N := by nlinarith
    nlinarith [show (0:ℝ) ≤ n by positivity]
  have h1 : (n.choose N : ℝ) ≤ Real.exp (N * (ℓ / (((k + 2 : ℕ) : ℝ) - 1))) := by
    rw [Real.exp_nat_mul]
    exact le_trans hch (pow_le_pow_left₀ (by positivity) hbase N)
  have h2 : (1 - p) ^ (N.choose (k + 2)) = Real.exp (-(lb * (N.choose (k + 2) : ℝ))) := by
    rw [hlbdef, show -(-Real.log (1 - p) * (N.choose (k + 2) : ℝ)) =
      (N.choose (k + 2) : ℝ) * Real.log (1 - p) by ring, Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [h2]
  calc (n.choose N : ℝ) * Real.exp (-(lb * (N.choose (k + 2) : ℝ)))
      ≤ Real.exp (N * (ℓ / (((k + 2 : ℕ) : ℝ) - 1))) * Real.exp (-(lb * (N.choose (k + 2) : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (N * (ℓ / (((k + 2 : ℕ) : ℝ) - 1)) - lb * (N.choose (k + 2) : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-ℓ * L) := by
        apply Real.exp_le_exp.2
        have : (((k + 2 : ℕ) : ℝ) - 1) = (k:ℝ) + 1 := by push_cast; ring
        rw [this]
        have e : (N:ℝ) * (ℓ / ((k:ℝ) + 1)) = (N:ℝ) * ℓ / ((k:ℝ) + 1) := by ring
        rw [e]; linarith
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
lemma horizon_facts (n r : ℕ) (p : unitInterval) (ε κ : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (hκ : 0 < κ ∧ κ < 1 / Real.exp 1) (hp0 : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1) (hL : 0 < scale n r p) :
    1 ≤ blockLength n r p κ ∧ 192 ≤ blockCount ε ∧ 2 ≤ horizon n r p ε κ := by
  have hK : (192:ℝ) ≤ blockCount ε := by
    unfold blockCount
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ (pow_pos hε.1 2)]
    nlinarith
  have hK' : 192 ≤ blockCount ε := by exact_mod_cast hK
  have hκ1 : 1 < 1 / κ := by
    rw [lt_div_iff₀ hκ.1]
    have : 1 / Real.exp 1 < 1 := by
      rw [div_lt_one (Real.exp_pos 1)]; exact Real.one_lt_exp_iff.2 one_pos
    linarith
  have hτ : 0 < noiseRate n r p κ := by
    unfold noiseRate
    exact div_pos (Real.log_pos hκ1) (mul_pos hp0 (pow_pos hL _))
  have hm : 1 ≤ blockLength n r p κ := by
    unfold blockLength
    rw [Nat.one_le_ceil_iff]
    refine div_pos (Real.log_pos ?_) hτ
    rw [lt_div_iff₀ (by linarith)]
    have := Real.add_one_le_exp 1
    nlinarith
  refine ⟨hm, hK', ?_⟩
  unfold horizon
  nlinarith
end L45MO
end RandomIsetThreshold.Degree
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.L45MO
universe u_lemma_4_5_M
theorem solution
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 / 2 ∧ ∃ n₁ : ℕ, 4 ≤ n₁ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₁ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ κ : ℝ, 0 < κ ∧ κ < 1 / Real.exp 1 → noiseRate n r p κ ≤ 1 / 2 →
      ∀ (Ω : Type u_lemma_4_5_M) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Cube n r → Ω → Vector n), SeedMeasurable f →
      let T := horizon n r p ε κ
      let K := blockCount ε
      let L := scale n r p
      let ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
      sectionProbability (n := n) (r := r) p κ μ (eventM p ε κ)ᶜ ≤ (T : ℝ) ^ 2 * Real.exp (-ell * L) := by
  classical
  obtain ⟨d₀, hd₀, ξ₀, hξ₀, n₀, hn₀, H⟩ := claim_4_7 r hr ε hε.1
  refine ⟨d₀, hd₀, min ξ₀ (1/2), lt_min hξ₀ (by norm_num), min_le_right _ _, max n₀ 4,
    le_max_right _ _, ?_⟩
  intro d ξ hd hξ hξ' n hn p hreg κ hκ hτ Ω _ μ _ f hf T K L ell
  have hL47 := H d ξ hd hξ (le_trans hξ' (min_le_left _ _)) n (le_trans (le_max_left _ _) hn) p hreg
  have hn1 : 1 ≤ n := le_trans (by norm_num) (le_trans (le_max_right n₀ 4) hn)
  obtain ⟨hp0, hp1, hℓe⟩ := regime_basic n r hr p d ξ (le_trans hd₀ hd) hn1 hreg
  set c := Real.rpow (p:ℝ) (1 / ((r:ℝ) - 1)) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hc1 : c ≤ 1 := by
    have hr1 : (0:ℝ) ≤ 1 / ((r:ℝ) - 1) := by
      have : (2:ℝ) ≤ r := by exact_mod_cast hr
      exact div_nonneg zero_le_one (by linarith)
    exact Real.rpow_le_one hp0.le p.2.2 hr1
  have hLL : 4 * Real.exp 1 * (r:ℝ) / c ≤ scale n r p := le_trans hL47 (min_le_left _ _)
  have hE : (2.7:ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hrpos : (0:ℝ) < r := by have : (2:ℝ) ≤ r := by exact_mod_cast hr
                               linarith
  have hge : 4 * Real.exp 1 * (r:ℝ) ≤ 4 * Real.exp 1 * (r:ℝ) / c := by
    rw [le_div_iff₀ hcpos]
    have := mul_le_mul_of_nonneg_left hc1 (by positivity : (0:ℝ) ≤ 4 * Real.exp 1 * r); linarith
  have hL1 : 10 * (r:ℝ) ≤ scale n r p := by nlinarith
  have hL2 : Real.exp 1 ≤ scale n r p * c := by
    have := (div_le_iff₀ hcpos).1 hLL
    have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
    have : Real.exp 1 ≤ 4 * Real.exp 1 * r := by nlinarith [Real.exp_pos 1]
    linarith
  have hLpos : 0 < scale n r p := by nlinarith
  have hℓ1 : 1 ≤ ell := by
    show 1 ≤ Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]; exact hℓe
  have hrel := scale_rel n r hr p hp0 hp1 (le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hℓe)
  obtain ⟨-, -, hT2⟩ := horizon_facts n r p ε κ hε hκ hp0 hp1 hLpos
  set N : ℕ := ⌈3 * scale n r p⌉₊ with hNdef
  have hN1 : 3 * scale n r p ≤ N := Nat.le_ceil _
  have hN2 : (N:ℝ) ≤ 3 * scale n r p + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  let S : Set (PathSample n r) :=
    ⋃ i ∈ Finset.range (T + 1), ⋃ J ∈ Finset.powersetCard N (Finset.univ : Finset (Fin n)),
      {y | ∀ e ∈ edgesIn (r := r) J, pathGraph y i e = false}
  have hterm := term44 n r hr (p:ℝ) hp0 hp1 hn1 (scale n r p) hrel (by linarith) hL1 hL2 N hN1 hN2
  apply section_le_of_subset p κ μ _ S
  · intro z hz
    simp only [eventM, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt] at hz
    obtain ⟨i, hi, I, hI, hcard⟩ := hz
    have hNI : N ≤ I.card := Nat.ceil_le.2 hcard
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hNI
    simp only [S, Set.mem_iUnion]
    refine ⟨i, Finset.mem_range.2 (by omega), J, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJ⟩, ?_⟩
    intro e he
    simp only [edgesIn, Finset.mem_filter] at he
    by_contra hne
    exact hI e (by simpa using hne) (he.2.trans hJI)
  · positivity
  · show pathLaw n r p (rateParameter n r p κ) S ≤ _
    calc pathLaw n r p (rateParameter n r p κ) S
        ≤ ∑ i ∈ Finset.range (T + 1), ∑ J ∈ Finset.powersetCard N (Finset.univ : Finset (Fin n)),
            pathLaw n r p (rateParameter n r p κ) {y | ∀ e ∈ edgesIn (r := r) J, pathGraph y i e = false} := by
          refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun i _ => ?_)
          exact measure_biUnion_finset_le _ _
      _ = ∑ i ∈ Finset.range (T + 1), ∑ J ∈ Finset.powersetCard N (Finset.univ : Finset (Fin n)),
            ENNReal.ofReal (1 - (p:ℝ)) ^ (N.choose r) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J hJ => ?_
          rw [pathLaw_edges_absent p _ (edgesIn J) (fun _ => i), card_edgesIn,
            (Finset.mem_powersetCard.1 hJ).2]
      _ = ENNReal.ofReal (((T:ℝ) + 1) * ((n.choose N : ℝ) * (1 - (p:ℝ)) ^ (N.choose r))) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by linarith)]
          push_cast
          congr 1
          · rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
          · rw [ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((T : ℝ) ^ 2 * Real.exp (-ell * L)) := by
          apply ENNReal.ofReal_le_ofReal
          have hT : (2:ℝ) ≤ T := by exact_mod_cast hT2
          have hx : 0 ≤ Real.exp (-ell * L) := (Real.exp_pos _).le
          calc ((T:ℝ) + 1) * ((n.choose N : ℝ) * (1 - (p:ℝ)) ^ (N.choose r))
              ≤ ((T:ℝ) + 1) * Real.exp (-ell * L) :=
                mul_le_mul_of_nonneg_left hterm (by positivity)
            _ ≤ (T:ℝ) ^ 2 * Real.exp (-ell * L) :=
                mul_le_mul_of_nonneg_right (by nlinarith) hx
