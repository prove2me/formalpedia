-- Prove2me | solution 1 for TestableSanitization.Robust.torus_ratio_programs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:47:23.125679+00:00
-- url     : https://prove2.me/submissions/5e492c13-2c62-4aff-a555-2d48d5e086ac
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ad.hex_8b.Thm_TestableSanitization_Robust_cube_loop_programs
open MeasureTheory

open TestableSanitization.Robust Metric Set
private theorem cube_transfer (d : ℕ) (hd : 1 ≤ d) :
    let ν := Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1)
    let W := fun x : Fin d → UnitAddCircle =>
      (4:ℝ) • (WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin d => (-1/2:ℝ)) x).val : Pt d)
    ∃ p : ℝ, (1 / (4 * (d:ℝ)))^d ≤ p ∧ Measurable W ∧
      ∀ h : Pt d → ℝ, Measurable h →
        (∫ x, (closedBall (0 : Pt d) 1).indicator h (W x) ∂ν) =
           p * ∫ w, h w ∂U d := by
  intro ν W
  let B := closedBall (0 : Pt d) 1
  let c := fun _ : Fin d => (-1/2:ℝ)
  let D := {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (c i) (c i + 1)}
  let J := fun x : Fin d → UnitAddCircle => (UnitAddTorus.measurableEquivPiIoc c x).val
  have hj : MeasurePreserving J ν (volume.restrict D) := by
    have hp := UnitAddTorus.measurePreserving_equivPiIoc c
    exact (measurePreserving_subtype_coe (MeasurableSet.univ_pi' (fun i => measurableSet_Ioc))).comp hp
  let F := fun x : Fin d → ℝ => (4:ℝ) • (WithLp.toLp 2 x : Pt d)
  have mf : Measurable F := by unfold F; fun_prop
  have mw : Measurable W := mf.comp hj.measurable
  have inc : F ⁻¹' B ⊆ D := by
    intro x hx i
    have h : 4 * ‖(WithLp.toLp 2 x : Pt d)‖ ≤ 1 := by
      simpa [B,F,mem_closedBall,norm_smul] using hx
    have hi : |x i| ≤ ‖(WithLp.toLp 2 x : Pt d)‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 x : Pt d) i
    rw [abs_le] at hi
    change -1/2 < x i ∧ x i ≤ -1/2 + 1
    constructor <;> linarith
  let a := ((4:ℝ)^d)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have dist : (ν.restrict (W ⁻¹' B)).map W = ENNReal.ofReal a • volume.restrict B := by
    ext A hm
    rw [Measure.map_apply mw hm,Measure.restrict_apply (mw hm),← Set.preimage_inter,
      Measure.smul_apply,Measure.restrict_apply hm,smul_eq_mul]
    have hi : F ⁻¹' (A ∩ B) ⊆ D := fun x hx => inc hx.2
    have hme := mf (hm.inter (show MeasurableSet B from measurableSet_closedBall))
    change ν (J ⁻¹' (F ⁻¹' (A ∩ B))) = _
    rw [hj.measure_preimage hme.nullMeasurableSet,Measure.restrict_apply hme,
      Set.inter_eq_self_of_subset_left hi]
    let H := fun x : Pt d => (4:ℝ) • x
    have hmH : Measurable H := by unfold H; fun_prop
    change volume ((WithLp.toLp 2) ⁻¹' (H ⁻¹' (A ∩ B))) = _
    rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (hmH (hm.inter measurableSet_closedBall)).nullMeasurableSet]
    unfold H
    rw [Measure.addHaar_preimage_smul volume (by norm_num : (4:ℝ) ≠ 0)]
    simp [Pt,a,B]
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hb : (1/(d:ℝ))^d ≤ (volume B).toReal := by
    let A := fun _ : Fin d => Icc (0:ℝ) (1/d)
    have hsub : univ.pi A ⊆ (WithLp.toLp 2) ⁻¹' B := by
      intro x hx
      change (WithLp.toLp 2 x : Pt d) ∈ closedBall 0 1
      rw [mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        PiLp.norm_sq_eq_of_L2]
      have h (i : Fin d) : ‖x i‖^2 ≤ 1/(d:ℝ) := by
        obtain ⟨h1,h2⟩ := hx i (mem_univ i)
        rw [Real.norm_eq_abs,sq_abs]
        have h3 : x i ≤ 1 := h2.trans ((div_le_one hd0).mpr hd1)
        nlinarith
      refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
      simp [hd0.ne']
    have hv := measure_mono (μ := volume) hsub
    rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (show MeasurableSet B from measurableSet_closedBall).nullMeasurableSet] at hv
    have hv' := ENNReal.toReal_mono (show volume B ≠ ⊤ from measure_closedBall_lt_top.ne) hv
    rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl,Measure.pi_pi] at hv'
    simpa [A,Real.volume_Icc,ENNReal.toReal_pow,ENNReal.toReal_ofReal (show 0 ≤ 1/(d:ℝ) by positivity)] using hv'
  refine ⟨a * (volume B).toReal,?_,mw,?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb ha.le)
    simp [a,mul_pow,mul_comm]
  intro h hh
  have he : (fun x => B.indicator h (W x)) = (W ⁻¹' B).indicator (fun x => h (W x)) := by
    ext x
    by_cases hx : W x ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ W ⁻¹' B from hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ W ⁻¹' B from hx)]
  have hpos : (volume B).toReal ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hb)
  change (∫ x, B.indicator h (W x) ∂ν) = _
  rw [he,integral_indicator (mw measurableSet_closedBall),← integral_map mw.aemeasurable
    hh.aestronglyMeasurable,dist,integral_smul_measure,ENNReal.toReal_ofReal ha.le]
  unfold U RegretBandits.Nonlinear.uniformBall
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul]
  unfold B at *
  field_simp
private theorem floor_grid (d : ℕ) (hd : 1 ≤ d) (s R : ℝ) (hs : 0 < s) :
    let t := s / (16 * (d:ℝ))
    let M := ⌈R/t⌉₊
    let Q := fun y : Pt d => (WithLp.toLp 2 (fun i : Fin d =>
      t * (↑(max (-(M:ℤ)) (min (M:ℤ) ⌊y i / t⌋)) : ℝ)) : Pt d)
    ∃ (q : Fin ((2*M+1)^d) → Pt d) (idx : Pt d → Fin ((2*M+1)^d)),
      (∀ y, q (idx y) = Q y) ∧
      ∀ y : Pt d, (∀ i, |y i| ≤ R) → ‖y - q (idx y)‖ ≤ s / (16 * Real.sqrt d) := by
  intro t M Q
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : 0 < t := by unfold t; positivity
  let I := ↥(Finset.Icc (-(M:ℤ)) (M:ℤ))
  have hcard : Fintype.card (Fin d → I) = (2*M+1)^d := by
    rw [Fintype.card_fun,Fintype.card_fin]
    congr 1
    unfold I
    rw [Fintype.card_coe,Int.card_Icc]
    omega
  let e := Fintype.equivFinOfCardEq hcard
  let q := fun j => (WithLp.toLp 2 (fun i => t * (↑(e.symm j i).val : ℝ)) : Pt d)
  let idx := fun y : Pt d => e (fun i =>
    ⟨max (-(M:ℤ)) (min (M:ℤ) ⌊y i / t⌋), Finset.mem_Icc.mpr ⟨le_max_left _ _,
      max_le (by omega) (min_le_left _ _)⟩⟩)
  have eq (y : Pt d) : q (idx y) = Q y := by simp [q,idx,Q]
  refine ⟨q,idx,eq,?_⟩
  intro y hy
  rw [eq,← sq_le_sq₀ (norm_nonneg _) (by positivity),PiLp.norm_sq_eq_of_L2]
  have h (i : Fin d) : ‖(y-Q y) i‖^2 ≤ t^2 := by
    have hm : R/t ≤ (M : ℝ) := Nat.le_ceil _
    have hi := abs_le.mp (hy i)
    have hlo : -(M:ℤ) ≤ ⌊y i/t⌋ := by
      rw [Int.le_floor,Int.cast_neg,Int.cast_natCast]
      exact (neg_le_neg hm).trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right hi.1 ht.le)
    have hhi : ⌊y i/t⌋ ≤ (M:ℤ) := by
      have h' := (Int.floor_le (y i/t)).trans ((div_le_div_of_nonneg_right hi.2 ht.le).trans hm)
      rw [← Int.cast_le (R := ℝ),Int.cast_natCast]
      exact h'
    change ‖y i - t * (↑(max (-(M:ℤ)) (min (M:ℤ) ⌊y i/t⌋)) : ℝ)‖^2 ≤ _
    rw [min_eq_right hhi,max_eq_right hlo,Real.norm_eq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [(le_div_iff₀ ht).mp (Int.floor_le (y i/t)),
      (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (y i/t))]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,t,
    div_pow,mul_pow,Real.sq_sqrt hd0.le]
  field_simp

theorem solution :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (d : ℕ) (α η ζ μ : ℝ), 1 ≤ d → 1 < α → 0 < η → η < 1 / 2 → 0 < ζ → ζ < 1 / 2 → 0 < μ →
        ∃ P E : Program, Admissible P ∧ Admissible E ∧ Deterministic E ∧
          (∀ r : ℝ, 0 < r → ∀ f : Pt d → ℝ, IsClassifier f →
            ∀ (D : Measure (Pt d)) [IsProbabilityMeasure D],
            (∫⁻ x, ENNReal.ofReal ‖x‖ ∂D) ≤ ENNReal.ofReal μ →
            let L := α * r
            let b := bParam d L r
            let m := mParam (η / 3) ζ
            let K := KParam b m ζ
            let s := sParam d L r
            ∃ (n : ℕ) (q : Fin n → Pt d) (idx : Pt d → Fin n)
              (g : Fin n → (Fin d → UnitAddCircle) → ℝ) (p : ℝ) (N : ℕ),
              0 < n ∧ 0 < p ∧ 0 < N ∧ 512 * (n : ℝ) ≤ ζ * N * p^2 ∧
              (∀ y : Pt d, (∀ i, |y i| ≤ r + μ / (η / 2)) →
                ‖y - q (idx y)‖ ≤ s / (16 * Real.sqrt d)) ∧
              let ν := Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1)
              let S := fun ω : Streams d =>
                ((fun i : Fin d => ((ω.2.1 i.val : ℝ) : UnitAddCircle)),
                 (fun i : Fin d => ((ω.2.1 (d+i.val) : ℝ) : UnitAddCircle)))
              (∀ i, Measurable (g i) ∧ (∀ x, |g i x| ≤ 1) ∧
                (∫ x, |g i x| ∂ν) = p ∧
                (∫ x, g i x ∂ν) = p * ∫ z, f (q i + s • z) ∂U d) ∧
              let avg := fun (h : (Fin d → UnitAddCircle) → ℝ) (ω : Streams d) =>
                (∑ j : Fin N, h (j.val • (S ω).1 + (S ω).2)) / N
              let G := fun i ω => avg (g i) ω / avg (fun x => |g i x|) ω
              ∀ ω : Streams d,
                (Accepts P d f (inputs d α η ζ μ r) ω ↔
                  isoStat f L b m K (fun i => ω.1 i.val,
                    fun i j => ω.2.2 (i.val * K + j.val)) ≤ η / 3) ∧
                ∀ M, AcceptsWith P d f (inputs d α η ζ μ r) ω M →
                  EvalTotal E d f M ∧
                  outputFn E d f M = fun y =>
                    if 3 / 5 < (1 - f y * G (idx y) ω) / 2 then -f y else f y) ∧
          CostBounded d α η ζ μ
            (fun _ => C * (Real.log (1 / ζ) / η) + C)
            (fun r => C * ((Real.log (1 / ζ) / η) * Real.log ((Real.log (1 / ζ) / η) / ζ) *
                (α * r / sParam d (α * r) r) ^ d) + C)
            (fun r => C * ((d : ℝ) * ((Real.log (1 / ζ) / η) *
                Real.log ((Real.log (1 / ζ) / η) / ζ) * (α * r / sParam d (α * r) r) ^ d) +
                (d : ℝ) ^ 2 * Real.log (1 + μ / r)) *
                Real.log (2 + d + 1 / η + 1 / ζ) ^ k + C)
            P := by




  classical
  obtain ⟨C,k,hC,h⟩ := cube_loop_programs
  refine ⟨C,k,hC,?_⟩
  intro d α η ζ μ hd hα hη hη' hζ hζ' hμ
  obtain ⟨P,E,hP,hE,hdet,hprog,hcost⟩ := h d α η ζ μ hd hα hη hη' hζ hζ' hμ
  refine ⟨P,E,hP,hE,hdet,?_,hcost⟩
  intro r hr f hf D inst hD
  let L := α*r
  let s := sParam d L r
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hL : r < L := by unfold L; nlinarith
  have hs : 0 < s := by
    unfold s sParam
    rw [sub_pos,Real.lt_sqrt (by positivity),div_pow,Real.sq_sqrt hd0.le,mul_pow]
    norm_num
    nlinarith
  let t := s / (16 * (d:ℝ))
  let R := r + μ / (η / 2)
  let M := ⌈R/t⌉₊
  let n := (2*M+1)^d
  let a := (1 / (4 * (d:ℝ)))^d
  let N := ⌈512 * (n:ℝ) / (ζ * a^2)⌉₊
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < a := by unfold a; positivity
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨q,idx,eq,near⟩ := floor_grid d hd s R hs
  obtain ⟨p,hp,mw,law⟩ := cube_transfer d hd
  let W := fun x : Fin d → UnitAddCircle =>
    (4:ℝ) • (WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc
      (fun _ : Fin d => (-1/2:ℝ)) x).val : Pt d)
  let B := closedBall (0 : Pt d) 1
  let g := fun (i : Fin n) (x : Fin d → UnitAddCircle) =>
    B.indicator (fun w => f (q i + s • w)) (W x)
  refine ⟨n,q,idx,g,p,N,hn,ha.trans_le hp,hN,?_,near,?_,?_⟩
  · have hceil : 512 * (n:ℝ) / (ζ * a^2) ≤ (N:ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity),← mul_assoc,mul_comm _ ζ] at hceil
    exact hceil.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hp 2) (by positivity))
  · intro i
    have mf : Measurable (fun w : Pt d => f (q i + s • w)) := hf.1.comp (by fun_prop)
    have hab (x : Fin d → UnitAddCircle) :
        |g i x| = B.indicator (fun _ => (1:ℝ)) (W x) := by
      unfold g
      by_cases hx : W x ∈ B
      · rw [indicator_of_mem hx,indicator_of_mem hx]
        rcases hf.2 (q i + s • W x) with hz|hz <;> norm_num [hz]
      rw [indicator_of_notMem hx,indicator_of_notMem hx,abs_zero]
    refine ⟨(mf.indicator measurableSet_closedBall).comp mw,?_,?_,law _ mf⟩
    · intro x
      rw [hab]
      by_cases hx : W x ∈ B <;> simp [hx]
    · simp_rw [hab]
      simpa [B,W] using law (fun _ => (1:ℝ)) measurable_const
  · intro avg G ω
    refine ⟨(hprog r hr f hf ω).1,?_⟩
    intro mem hmem
    obtain ⟨he,ho⟩ := (hprog r hr f hf ω).2 mem hmem
    refine ⟨he,ho.trans ?_⟩
    funext y
    dsimp only [G,avg,g]
    simp only [eq y]
    rfl
