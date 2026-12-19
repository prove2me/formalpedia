-- Prove2me | solution 1 for TestableSanitization.Robust.isolation_correction_programs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:00:30.369971+00:00
-- url     : https://prove2.me/submissions/7d67e0b7-c97a-472e-8c47-c233711da30d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7c.hex_bf.Thm_TestableSanitization_Robust_grid_score_programs
import Theorems.hex_10.hex_8b.Thm_TestableSanitization_Robust_lemma_37

open MeasureTheory TestableSanitization.Robust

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
            ∃ (F : Streams d → (Fin m → Pt d) × (Fin m → Fin K → Pt d)) (N : Set (Streams d)),
              MeasurePreserving F (streamLaw D) (isoLaw D m K) ∧
              streamLaw D N ≤ ENNReal.ofReal (ζ / 2) ∧
              ∀ ω, ω ∉ N →
                (Accepts P d f (inputs d α η ζ μ r) ω ↔ isoStat f L b m K (F ω) ≤ η / 3) ∧
                ∀ M, AcceptsWith P d f (inputs d α η ζ μ r) ω M →
                  EvalTotal E d f M ∧ ∃ H : Pt d → ℝ,
                    (∀ y : Pt d, (∀ i, |y i| ≤ r + μ / (η / 2)) →
                      |H y - lns f (sParam d L r) y| ≤ 1 / 8) ∧
                    outputFn E d f M = fun y => if 3 / 5 < H y then -f y else f y) ∧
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
  obtain ⟨C,k,hC,h⟩ := grid_score_programs
  refine ⟨C,k,hC,?_⟩
  intro d α η ζ μ hd hα hη hη' hζ hζ' hμ
  obtain ⟨P,E,hP,hE,hdet,hprog,hcost⟩ := h d α η ζ μ hd hα hη hη' hζ hζ' hμ
  refine ⟨P,E,hP,hE,hdet,?_,hcost⟩
  intro r hr f hf D inst hD
  let L := α*r
  let s := sParam d L r
  let b := bParam d L r
  let m := mParam (η/3) ζ
  let K := KParam b m ζ
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hL : r < L := by unfold L; nlinarith
  have hs : 0 < s := by
    unfold s sParam
    rw [sub_pos,Real.lt_sqrt (by positivity),div_pow,Real.sq_sqrt hd0.le,mul_pow]
    norm_num
    nlinarith
  let F := fun ω : Streams d =>
    ((fun i : Fin m => ω.1 i.val),fun (i : Fin m) (j : Fin K) => ω.2.2 (i.val*K+j.val))
  have hF : MeasurePreserving F (streamLaw D) (isoLaw D m K) := by
    have hx : MeasurePreserving (fun (w : ℕ → Pt d) (i : Fin m) => w i.val)
        (Measure.infinitePi fun _ : ℕ => D) (Measure.pi fun _ : Fin m => D) := by
      refine ⟨by fun_prop,?_⟩
      rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,Measure.infinitePi_eq_pi]
    let σ := fun p : (Σ _ : Fin m, Fin K) => p.1.val*K+p.2.val
    have hi : Function.Injective σ := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ he
      change i.val*K+j.val = i'.val*K+j'.val at he
      have heq : i.val = i'.val := by
        rcases lt_trichotomy i.val i'.val with hlt|hmid|hgt
        · have hle := Nat.mul_le_mul_right K hlt
          rw [Nat.succ_mul] at hle
          omega
        · exact hmid
        · have hle := Nat.mul_le_mul_right K hgt
          rw [Nat.succ_mul] at hle
          omega
      have : i = i' := Fin.ext heq
      subst i'
      have : j = j' := Fin.ext (by omega)
      subst j'
      rfl
    have hz : MeasurePreserving (fun (w : ℕ → Pt d) p => w (σ p))
        (Measure.infinitePi fun _ : ℕ => U d)
        (Measure.infinitePi fun _ : (Σ _ : Fin m, Fin K) => U d) :=
      ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj hi⟩
    have hc := Measure.infinitePi_map_piCurry (fun (_ : Fin m) (_ : Fin K) => U d)
    have hcur : MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : Fin K) => Pt d))
        (Measure.infinitePi fun _ : (Σ _ : Fin m, Fin K) => U d)
        (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin K => U d) :=
      ⟨by fun_prop,by simpa only [Measure.infinitePi_eq_pi] using hc⟩
    exact hx.prod ((hcur.comp hz).comp measurePreserving_snd)
  obtain ⟨n,q,idx,G,hn,hgrid,hG,hout⟩ := hprog r hr f hf D hD
  let u := fun y : Pt d => ∫ z, f (y + s • z) ∂U d
  let A := fun i : Fin n => {ω : Streams d | 1/8 < |G i ω - u (q i)|}
  have tail (i : Fin n) : streamLaw D (A i) ≤ ENNReal.ofReal (ζ / (2*n)) := by
    let Y := fun ω => ENNReal.ofReal ((G i ω - u (q i))^2)
    have hm : Measurable Y := (((hG i).1.sub measurable_const).pow_const 2).ennreal_ofReal
    have hp := meas_ge_le_lintegral_div (μ := streamLaw D) hm.aemeasurable
      (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/64)).ne' ENNReal.ofReal_ne_top
    refine (measure_mono ?_).trans (hp.trans ((ENNReal.div_le_div_right (hG i).2 _).trans ?_))
    · intro ω hw
      change 1/8 < |G i ω - u (q i)| at hw
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_abs (G i ω - u (q i))]
    · rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine ⟨F,⋃ i, A i,hF,?_,?_⟩
  · refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun i _ => tail i)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  intro ω hω
  refine ⟨(hout ω).1,?_⟩
  intro M hacc
  obtain ⟨ht,he⟩ := (hout ω).2 M hacc
  refine ⟨ht,fun y => (1-f y * G (idx y) ω)/2,?_,he⟩
  intro y hy
  have h1 : |G (idx y) ω - u (q (idx y))| ≤ 1/8 :=
    le_of_not_gt (fun hgt => hω (Set.mem_iUnion.mpr ⟨idx y,hgt⟩))
  have h2 : |u y - u (q (idx y))| ≤ 1/8 := by
    refine (lemma_37 d hd s hs f hf y (q (idx y))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hgrid y hy) (by positivity)).trans_eq ?_
    change 2 * Real.sqrt d / s * (s / (16 * Real.sqrt d)) = 1/8
    field_simp
    norm_num
  have h3 : |G (idx y) ω - u y| ≤ 1/4 := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  let T := {z : Pt d | f (y + s • z) ≠ f y}
  have hm : MeasurableSet T :=
    (measurableSet_eq_fun (hf.1.comp (by fun_prop)) measurable_const).compl
  have hu : u y = f y - lns f s y * (2 * f y) := by
    have hi : (fun z : Pt d => f (y+s • z)) = fun z => f y - T.indicator (fun _ => 2*f y) z := by
      funext z
      rcases hf.2 y with hy'|hy' <;> rcases hf.2 (y+s • z) with hz|hz <;>
        norm_num [T,Set.indicator,hy',hz]
    unfold u
    rw [hi,integral_sub (integrable_const _) ((integrable_const _).indicator hm),
      integral_indicator_const _ hm,integral_const]
    simp [measureReal_def,lns,lnsE,T]
  change |(1 - f y * G (idx y) ω)/2 - lns f s y| ≤ 1/8
  rw [abs_le] at h3 ⊢
  rcases hf.2 y with h|h <;> rw [h] at hu ⊢ <;> constructor <;> linarith
