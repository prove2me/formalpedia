-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:37:41.14225+00:00
-- url     : https://prove2.me/submissions/84e4de85-f625-4a56-8e1b-acbd09090eb6

import Theorems.hex_11.hex_89.Thm_SpatialHalfspace_FullLabels_star_protocol
import Theorems.hex_bb.hex_35.Thm_SpatialHalfspace_FullLabels_grid_substrate
import Theorems.hex_43.hex_ae.Thm_SpatialHalfspace_FullLabels_sample_success
import Theorems.hex_d5.hex_45.Thm_SpatialHalfspace_FullLabels_lemma_B_2
import Theorems.hex_0f.hex_e7.Thm_SpatialHalfspace_FullLabels_lemma_3_3

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace

namespace UBAux
open SpatialHalfspace.FullLabels

lemma card_range_filter_eq {N : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range N).filter P).card = (Finset.univ.filter fun i : Fin N => P i).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨i, h1⟩, h2, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩

/-- the quantizer `v ↦ ⌊clip(v)·G⌋ ∈ {0,…,G}` -/
noncomputable def qz (G : ℕ) (v : ℝ) : Fin (G + 1) :=
  ⟨min G ⌊max 0 (min 1 v) * G⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma qz_close (G : ℕ) (hG : 0 < G) (v η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    |((qz G v : ℕ) : ℝ) / G - η| ≤ |v - η| + 1 / G := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  set c := max 0 (min 1 v) with hc
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hcv : |c - η| ≤ |v - η| := by
    rw [hc]
    rcases le_total v 0 with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    rcases le_total v 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by norm_num)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hfl : (⌊c * G⌋₊ : ℝ) ≤ c * G := Nat.floor_le (by positivity)
  have hfl2 : c * G < (⌊c * G⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : ⌊c * G⌋₊ ≤ G := by
    apply Nat.floor_le_of_le
    calc c * G ≤ 1 * G := by gcongr
      _ = G := one_mul _
  have hq : ((qz G v : ℕ) : ℝ) = ⌊c * G⌋₊ := by
    simp only [qz, ← hc, min_eq_right hle]
  rw [hq]
  have h1 : |(⌊c * G⌋₊ : ℝ) / G - c| ≤ 1 / G := by
    rw [abs_le]; constructor
    · rw [div_sub' (ne_of_gt hGr)] ; rw [neg_le, ← neg_div, neg_sub, div_le_div_iff_of_pos_right hGr]
      linarith
    · rw [div_sub' (ne_of_gt hGr), div_le_div_iff_of_pos_right hGr]; linarith
  calc |(⌊c * G⌋₊ : ℝ) / G - η| = |((⌊c * G⌋₊ : ℝ) / G - c) + (c - η)| := by ring_nf
    _ ≤ |(⌊c * G⌋₊ : ℝ) / G - c| + |c - η| := abs_add_le _ _
    _ ≤ |v - η| + 1 / G := by linarith

lemma qz_le (G : ℕ) (hG : 0 < G) (v : ℝ) : 0 ≤ ((qz G v : ℕ) : ℝ) / G ∧ ((qz G v : ℕ) : ℝ) / G ≤ 1 := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hGr]
  exact_mod_cast Nat.le_of_lt_succ (qz G v).isLt

/-- mass of the `j`-th support point -/
noncomputable def mass (j : Fin 3) : ℝ := ![alpha, rho, rho] j

open Classical in
/-- the local estimate from a Boolean observation matrix -/
noncomputable def estB {N : ℕ} (b : Fin N → Fin 3 → Bool) (j : Fin 3) : ℝ :=
  ((Finset.univ.filter fun i : Fin N => b i j = true).card : ℝ) / N / mass j

open Classical in
/-- the Boolean observation matrix of terminal `u` from its first `N` samples -/
noncomputable def bmat {D : ℕ} (N : ℕ) (u : Term D) (s : SampleInp D) : Fin N → Fin 3 → Bool :=
  fun i j => decide (s i = (pairPoint u.1 j, true))

lemma bmat_measurable {D : ℕ} (N : ℕ) (u : Term D) : Measurable (bmat (D := D) N u) := by
  classical
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  refine measurable_to_bool ?_
  have : (fun s : SampleInp D => bmat N u s i j) ⁻¹' {true} =
      (fun s : SampleInp D => s i) ⁻¹' {(pairPoint u.1 j, true)} := by
    ext s; simp [bmat]
  rw [this]
  exact (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)

lemma bmat_congr {D : ℕ} (N : ℕ) (u : Term D) (s s' : SampleInp D)
    (h : ∀ i, i < N → s i = s' i) : bmat N u s = bmat N u s' := by
  funext i j; simp only [bmat, h i i.isLt]

open Classical in
lemma estB_bmat {D : ℕ} (N : ℕ) (u : Term D) (s : SampleInp D) (j : Fin 3) :
    estB (bmat N u s) j = (((Finset.range N).filter fun i => s i = (pairPoint u.1 j, true)).card : ℝ)
      / N / ![alpha, rho, rho] j := by
  rw [estB, card_range_filter_eq]
  simp [bmat, mass]

lemma card_vals (G : ℕ) : Fintype.card (Fin 3 → Fin (G + 1)) ≤
    Fintype.card (Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact Nat.le_pow_clog (by norm_num) _

/-- an injective binary code for triples of levels -/
noncomputable def code (G : ℕ) : (Fin 3 → Fin (G + 1)) ↪ (Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (card_vals G))

/-- the message of terminal `u` -/
noncomputable def msgF {D : ℕ} (G N : ℕ) (u : Term D) (s : SampleInp D) :
    Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool :=
  code G fun j => qz G (estB (bmat N u s) j)

/-- decoded levels -/
noncomputable def decodeV (G : ℕ) (m : Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) : Fin 3 → Fin (G + 1) :=
  Function.invFun (code G) m

lemma decodeV_code (G : ℕ) (v : Fin 3 → Fin (G + 1)) : decodeV G (code G v) = v :=
  Function.leftInverse_invFun (code G).injective v

/-- the root's estimate of the pair probability `η_{e,x_j}` -/
noncomputable def etaT {D : ℕ} (G : ℕ) (m : Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool)
    (e : Fin (D / 2)) (j : Fin 3) : ℝ :=
  (((decodeV G (m (e, false)) j : ℕ) : ℝ) / G + ((decodeV G (m (e, true)) j : ℕ) : ℝ) / G) / 2

lemma feasible_nonempty : feasiblePatterns.Nonempty := ⟨(false, false, false), by decide⟩

/-- the selected pattern of pair `e` -/
noncomputable def bsel {D : ℕ} (G : ℕ) (m : Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool)
    (e : Fin (D / 2)) : Bool × Bool × Bool :=
  (feasiblePatterns.exists_min_image (pairRisk (etaT G m e)) feasible_nonempty).choose

lemma bsel_spec {D : ℕ} (G : ℕ) (m : Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) (e : Fin (D / 2)) :
    bsel G m e ∈ feasiblePatterns ∧
      ∀ b ∈ feasiblePatterns, pairRisk (etaT G m e) (bsel G m e) ≤ pairRisk (etaT G m e) b :=
  (feasiblePatterns.exists_min_image (pairRisk (etaT G m e)) feasible_nonempty).choose_spec

/-- the root's classifier -/
noncomputable def hsel {D : ℕ} (hD : 2 ≤ D) (G : ℕ) (m : Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) :
    Vec D → Bool :=
  ((lemma_3_3 D hD).2.2.1 (bsel G m) fun e => (bsel_spec G m e).1).choose

lemma hsel_spec {D : ℕ} (hD : 2 ≤ D) (G : ℕ) (m : Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) :
    hsel hD G m ∈ homHalfspaces D ∧ ∀ e, pattern (hsel hD G m) e = bsel G m e :=
  ((lemma_3_3 D hD).2.2.1 (bsel G m) fun e => (bsel_spec G m e).1).choose_spec

lemma halfspace_measurable {D : ℕ} (h : Vec D → Bool) (hh : h ∈ homHalfspaces D) : Measurable h := by
  obtain ⟨w, rfl⟩ := hh
  refine measurable_to_bool ?_
  have : (halfspace w 0) ⁻¹' {true} = {x : Vec D | 0 < ⟪w, x⟫_ℝ + 0} := by
    ext x; simp [halfspace]
  rw [this]
  exact measurableSet_lt measurable_const ((measurable_const.inner measurable_id).add measurable_const)

lemma condProbOne_mem {D : ℕ} (Q : Measure (Example D)) [IsProbabilityMeasure Q] (x : Vec D) :
    0 ≤ condProbOne Q x ∧ condProbOne Q x ≤ 1 := by
  unfold condProbOne
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro z hz; simp only [Set.mem_singleton_iff] at hz; subst hz; simp

/-- arithmetic: the report length -/
lemma clog_bound (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 4) :
    (Nat.clog 2 ((⌈1 / ε⌉₊ + 1) ^ 3) : ℝ) ≤ 13 * (1 + Real.log (1 / ε)) := by
  set G := ⌈1 / ε⌉₊ with hG
  set L := Nat.clog 2 ((G + 1) ^ 3) with hL
  have hinv : 4 < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hGle : (G : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hG1 : (G : ℝ) + 1 ≤ 3 * (1 / ε) := by linarith
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  rcases Nat.lt_or_ge L 1 with hL1 | hL1
  · have : L = 0 := by omega
    rw [this, Nat.cast_zero]; positivity
  have hpow : 2 ^ (L - 1) < (G + 1) ^ 3 := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num)
      (show 1 < (G + 1) ^ 3 by
        have : 1 ≤ G := Nat.ceil_pos.mpr (by positivity)
        calc 1 < 2 ^ 3 := by norm_num
          _ ≤ (G + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3)
    simpa [hL] using this
  have hpowr : (2 : ℝ) ^ (L - 1) < ((G : ℝ) + 1) ^ 3 := by exact_mod_cast hpow
  have hlogs := Real.log_lt_log (by positivity) hpowr
  rw [Real.log_pow, Real.log_pow] at hlogs
  have hlg : Real.log ((G : ℝ) + 1) ≤ Real.log 3 + Real.log (1 / ε) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) hG1
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub hL1]; simp
  rw [hcast] at hlogs
  have h3 : ((L : ℝ) - 1) * Real.log 2 < 3 * (2 + Real.log (1 / ε)) := by
    push_cast at hlogs; nlinarith
  have : (L : ℝ) - 1 < 6 * (2 + Real.log (1 / ε)) := by
    by_contra hc; push Not at hc
    have : 6 * (2 + Real.log (1 / ε)) * (1 / 2) ≤ ((L : ℝ) - 1) * Real.log 2 := by
      apply mul_le_mul hc hl2.le (by norm_num) (by linarith)
    linarith
  linarith

/-- arithmetic: the sample count -/
lemma samples_bound (D : ℕ) (hD : 2 ≤ D) (ε δ : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ⌈512 * Real.log (6 * D / δ) / ε ^ 2⌉₊ ≤ ⌊5000 * Real.log ((D : ℝ) / δ) / ε ^ 2⌋₊ := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDd : 2 < (D : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]; nlinarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLpos : 0.69 < Real.log ((D : ℝ) / δ) :=
    lt_of_lt_of_le hl2 (Real.log_le_log (by norm_num) hDd.le)
  have hl6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
  have hsplit : Real.log (6 * D / δ) = Real.log 6 + Real.log ((D : ℝ) / δ) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε2' : ε ^ 2 < 1 := by nlinarith
  apply Nat.le_floor
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 512 * Real.log (6 * D / δ) / ε ^ 2 by
    rw [hsplit]; have := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num); positivity)
  have key : 512 * Real.log (6 * D / δ) / ε ^ 2 + 1 ≤ 5000 * Real.log ((D : ℝ) / δ) / ε ^ 2 := by
    rw [hsplit, div_add_one (ne_of_gt hε2), div_le_div_iff_of_pos_right hε2]
    nlinarith
  linarith

end UBAux

open SpatialHalfspace.FullLabels UBAux in
theorem solution : ∃ Csamp : ℝ, 0 < Csamp ∧ ∀ p : ℕ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
    ∀ D : ℕ, 2 ≤ D → ∀ ε δ : ℝ, 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 →
      ∃ (S : Substrate p (Term D)) (Pr : Protocol S (SampleInp D) (Vec D → Bool)),
        Pr.IsLearner true ∧ Pr.Achieves sampleModel (env (muD D)) ε (1 - δ) ∧
        (∀ Pt ∈ env (muD D), Pr.BM (sampleModel Pt) ≤
          ENNReal.ofReal (Cp * (D : ℝ) ^ (1 + 1 / (p : ℝ)) * (1 + Real.log (1 / ε)))) ∧
        Pr.UsesSamples ⌊Csamp * Real.log ((D : ℝ) / δ) / ε ^ 2⌋₊ := by
  refine ⟨5000, by norm_num, fun p hp => ?_⟩
  obtain ⟨Cg, hCg, hgrid⟩ := grid_substrate p hp
  refine ⟨13 * Cg, by positivity, fun D hD ε δ hε0 hε hδ0 hδ1 => ?_⟩
  obtain ⟨S, hroot, hadj, hlen⟩ := hgrid (Term D)
  set G := ⌈1 / ε⌉₊ with hGdef
  set N := ⌈512 * Real.log (6 * D / δ) / ε ^ 2⌉₊ with hNdef
  have hGpos : 0 < G := Nat.ceil_pos.mpr (by positivity)
  have hGr : (0 : ℝ) < G := by exact_mod_cast hGpos
  have hGinv : 1 / (G : ℝ) ≤ ε := by
    rw [div_le_iff₀ hGr]
    have : 1 / ε ≤ G := Nat.le_ceil _
    rw [div_le_iff₀ hε0] at this; linarith
  obtain ⟨Pr, hout, hlegal, hmeasT, hBM, hsym, hsend, hhalt, hfinish, houtput⟩ :=
    star_protocol S hroot hadj (Nat.clog 2 ((G + 1) ^ 3)) (fun u s => msgF G N u s)
      (fun m => hsel hD G m)
  have hmsg_meas : ∀ u : Term D, Measurable (msgF (D := D) G N u) := fun u =>
    (measurable_of_countable (fun b : Fin N → Fin 3 → Bool =>
      code G fun j => qz G (estB b j))).comp (bmat_measurable N u)
  have hmsg_congr : ∀ (u : Term D) (s s' : SampleInp D), (∀ i, i < N → s i = s' i) →
      msgF G N u s = msgF G N u s' := by
    intro u s s' h; simp only [msgF, bmat_congr N u s s' h]
  have hNle := samples_bound D hD ε δ hε0 hε hδ0 hδ1
  refine ⟨S, Pr, ?_, ?_, ?_, ?_⟩
  · -- IsLearner
    refine ⟨hmeasT hmsg_meas, ?_, ?_⟩
    · have hM : Measurable fun x : Term D → SampleInp D => fun u => msgF G N u (x u) :=
        measurable_pi_lambda _ fun u => (hmsg_meas u).comp (measurable_pi_apply u)
      have hg : Measurable fun q : (Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) × Vec D =>
          hsel hD G q.1 q.2 :=
        measurable_from_prod_countable_right fun m =>
          halfspace_measurable _ (hsel_spec hD G m).1
      have : (fun q : ((Term D → SampleInp D) × Pr.Tape) × Vec D => Pr.rootOutput q.1.1 q.1.2 q.2) =
          (fun q : (Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool) × Vec D => hsel hD G q.1 q.2) ∘
            (fun q : ((Term D → SampleInp D) × Pr.Tape) × Vec D =>
              ((fun u => msgF G N u (q.1.1 u)), q.2)) := by
        funext q; simp only [Function.comp, hout]
      rw [this]
      exact hg.comp ((hM.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    · intro _ x R; rw [hout]; exact (hsel_spec hD G _).1
  · -- Achieves
    refine ⟨?_, fun Pt _ => hlegal _, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro v w k R hist s
        refine ⟨N, fun s' hs' => hsend v w k R hist s s' fun u => hmsg_congr u s s' hs'⟩
      · intro v k R hist s; exact ⟨0, fun s' _ => hhalt v k R hist _ _⟩
      · intro v R hist s; exact ⟨0, fun s' _ => hfinish v R hist _ _⟩
      · intro R st s; exact ⟨0, fun s' _ => houtput R st _ _⟩
    · intro Pt hPt
      have hsucc := sample_success D hD ε δ hε0 hε hδ0 hδ1 N (Nat.le_ceil _) Pt hPt
      set good := {x : Term D → SampleInp D | ∀ u : Term D, ∀ j : Fin 3,
        |(((Finset.range N).filter fun i => x u i = (pairPoint u.1 j, true)).card : ℝ) / N /
          (![alpha, rho, rho] j) - condProbOne (Pt u) (pairPoint u.1 j)| ≤ 2 * ε} with hgood
      have hsub : good ×ˢ (Set.univ : Set Pr.Tape) ⊆ Pr.successSet Pt ε := by
        rintro ⟨x, R⟩ ⟨hx, -⟩
        simp only [Protocol.successSet, Set.mem_setOf_eq]
        rw [hout]
        set m : Term D → Fin (Nat.clog 2 ((G + 1) ^ 3)) → Bool := fun u => msgF G N u (x u)
        have hdec : ∀ u j, ((decodeV G (m u) j : ℕ) : ℝ) / G =
            ((qz G (estB (bmat N u (x u)) j) : ℕ) : ℝ) / G := by
          intro u j; simp only [m, msgF, decodeV_code]
        have hloc : ∀ u j, |((decodeV G (m u) j : ℕ) : ℝ) / G - condProbOne (Pt u) (pairPoint u.1 j)|
            ≤ 3 * ε := by
          intro u j
          haveI := (hPt u).1
          rw [hdec]
          have h1 := qz_close G hGpos (estB (bmat N u (x u)) j) _
            (condProbOne_mem (Pt u) (pairPoint u.1 j)).1 (condProbOne_mem (Pt u) (pairPoint u.1 j)).2
          have h2 := hx u j
          rw [← estB_bmat] at h2
          linarith
        have hclose : ∀ e j, |etaT G m e j - pairEta Pt e j| ≤ 3 * ε := by
          intro e j
          have ha := hloc (e, false) j
          have hb := hloc (e, true) j
          simp only [etaT, pairEta]
          rw [show ((((decodeV G (m (e, false)) j : ℕ) : ℝ) / G + ((decodeV G (m (e, true)) j : ℕ) : ℝ) / G) / 2 -
              (condProbOne (Pt (e, false)) (pairPoint e j) + condProbOne (Pt (e, true)) (pairPoint e j)) / 2) =
              ((((decodeV G (m (e, false)) j : ℕ) : ℝ) / G - condProbOne (Pt (e, false)) (pairPoint e j)) +
               (((decodeV G (m (e, true)) j : ℕ) : ℝ) / G - condProbOne (Pt (e, true)) (pairPoint e j))) / 2 by ring]
          rw [abs_div, abs_two]
          have := abs_add_le (((decodeV G (m (e, false)) j : ℕ) : ℝ) / G - condProbOne (Pt (e, false)) (pairPoint e j))
            (((decodeV G (m (e, true)) j : ℕ) : ℝ) / G - condProbOne (Pt (e, true)) (pairPoint e j))
          simp only at ha hb
          linarith
        have hrange : ∀ e j, 0 ≤ etaT G m e j ∧ etaT G m e j ≤ 1 := by
          intro e j
          have := qz_le G hGpos (estB (bmat N (e, false) (x (e, false))) j)
          have := qz_le G hGpos (estB (bmat N (e, true) (x (e, true))) j)
          simp only [etaT, hdec]
          constructor <;> linarith
        have hB2 := (lemma_B_2 D hD Pt hPt (3 * ε) (by positivity) (etaT G m) hrange hclose
          (bsel G m) (bsel_spec G m)).2 (hsel hD G m) (hsel_spec hD G m).1 (hsel_spec hD G m).2
        have : 2 * (alpha + 2 * rho) * (3 * ε) ≤ ε := by
          have h1 : alpha + 2 * rho = 9 / 64 := by unfold rho alpha; norm_num
          rw [h1]; linarith
        linarith
      calc ENNReal.ofReal (1 - δ) ≤ sampleModel Pt good := hsucc
        _ = ((sampleModel Pt).prod Pr.tapeLaw) (good ×ˢ Set.univ) := by
          rw [Measure.prod_prod, measure_univ, mul_one]
        _ ≤ _ := measure_mono hsub
  · -- BM
    intro Pt hPt
    haveI : ∀ u, IsProbabilityMeasure (Pt u) := fun u => (hPt u).1
    haveI : IsProbabilityMeasure (sampleModel (D := D) Pt) := by
      unfold sampleModel iidStream; simp only; infer_instance
    refine le_trans (hBM _ this) ?_
    have hsum : ∑ e, ENNReal.ofReal (S.edgeLength e) = ENNReal.ofReal (∑ e, S.edgeLength e) :=
      (ENNReal.ofReal_sum_of_nonneg fun e _ => (S.ℓ_pos _ _ e.2.2).le).symm
    rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hL := clog_bound ε hε0 hε
    have hcard : (Fintype.card (Term D) : ℝ) ≤ D := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have : D / 2 * 2 ≤ D := Nat.div_mul_le_self D 2
      exact_mod_cast this
    have hpow : (Fintype.card (Term D) : ℝ) ^ (1 + 1 / (p : ℝ)) ≤ (D : ℝ) ^ (1 + 1 / (p : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hcard (by positivity)
    have hlen' : ∑ e, S.edgeLength e ≤ Cg * (D : ℝ) ^ (1 + 1 / (p : ℝ)) :=
      le_trans hlen (by gcongr)
    have hs0 : 0 ≤ ∑ e, S.edgeLength e :=
      Finset.sum_nonneg fun e _ => (S.ℓ_pos _ _ e.2.2).le
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    calc (Nat.clog 2 ((G + 1) ^ 3) : ℝ) * ∑ e, S.edgeLength e
        ≤ (13 * (1 + Real.log (1 / ε))) * (Cg * (D : ℝ) ^ (1 + 1 / (p : ℝ))) :=
          mul_le_mul hL hlen' hs0 (by positivity)
      _ = 13 * Cg * (D : ℝ) ^ (1 + 1 / (p : ℝ)) * (1 + Real.log (1 / ε)) := by ring
  · -- UsesSamples
    intro x x' R hxx
    have hm : ∀ u, msgF G N u (x u) = msgF G N u (x' u) := fun u =>
      hmsg_congr u _ _ fun i hi => hxx u i (lt_of_lt_of_le hi hNle)
    refine ⟨hsym x x' R hm, ?_⟩
    rw [hout, hout]; simp only [hm]
