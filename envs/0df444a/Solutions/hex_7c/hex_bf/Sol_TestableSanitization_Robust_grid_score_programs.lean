-- Prove2me | solution 1 for TestableSanitization.Robust.grid_score_programs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:23:56.759864+00:00
-- url     : https://prove2.me/submissions/3b3b044a-6d44-4fd6-bb83-b6a031465d8b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9a.hex_73.Thm_TestableSanitization_Robust_torus_ratio_programs
open MeasureTheory ProbabilityTheory TestableSanitization.Robust
private theorem seed_law {d : ℕ} (D : Measure (Pt d)) [IsProbabilityMeasure D] :
    MeasurePreserving (fun ω : Streams d =>
        ((fun i : Fin d => ((ω.2.1 i.val : ℝ) : UnitAddCircle)),
         (fun i : Fin d => ((ω.2.1 (d+i.val) : ℝ) : UnitAddCircle)))) (streamLaw D)
      ((Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle (T := 1))).prod
       (Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle (T := 1)))) := by
  have h : MeasurePreserving (fun x : unitInterval => ((x : ℝ) : UnitAddCircle))
      volume (AddCircle.haarAddCircle (T := 1)) := by
    have hu := UnitAddCircle.measurePreserving_mk 0
    have he : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle (T := 1) := by
      simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)
    rw [zero_add,he,Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))] at hu
    exact hu.comp (measurePreserving_subtype_coe measurableSet_Icc)
  let J := Fin d ⊕ Fin d
  let e : J → ℕ := Sum.elim (fun i => i.val) (fun i => d+i.val)
  have hi : Function.Injective e := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (Fin.ext hij)
    · change i.val = d+j.val at hij
      omega
    · change d+i.val = j.val at hij
      omega
    · change d+i.val = d+j.val at hij
      exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel hij))
  have he : MeasurePreserving (fun (w : ℕ → unitInterval) (i : J) => w (e i))
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))
      (Measure.pi fun _ : J => (volume : Measure unitInterval)) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_infinitePi_infinitePi_of_inj hi,Measure.infinitePi_eq_pi]
  have hc := measurePreserving_pi (fun _ : J => (volume : Measure unitInterval))
    (fun _ : J => AddCircle.haarAddCircle (T := 1))
    (f := fun _ : J => fun x : unitInterval => ((x:ℝ) : UnitAddCircle)) (fun _ => h)
  have hs := measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => AddCircle.haarAddCircle (T := 1))
  have hp : MeasurePreserving (fun ω : Streams d => ω.2.1) (streamLaw D)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)) := by
    unfold streamLaw
    exact measurePreserving_fst.comp measurePreserving_snd
  exact hs.comp (hc.comp (he.comp hp))
private theorem seed_mse {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d n : ℕ) (hn : 0 < n)
    (S : Ω → (Fin d → UnitAddCircle) × (Fin d → UnitAddCircle))
    (hS : MeasurePreserving S P
      ((Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle (T := 1))).prod
       (Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle (T := 1)))))
    (g : (Fin d → UnitAddCircle) → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal ((((∑ i : Fin n, g (i.val • (S ω).1 + (S ω).2)) / n) -
      ∫ x, g x ∂(Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1))) ^ 2) ∂P)
        ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
  let T := Fin d → UnitAddCircle
  let μ : Measure T := Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1)
  have shear (i : ℕ) : MeasurePreserving (fun x : T × T => (x.1,i • x.1 + x.2))
      (μ.prod μ) (μ.prod μ) := by
    induction i with
    | zero => simp; exact MeasurePreserving.id _
    | succ i ih =>
      convert (measurePreserving_prod_add μ μ).comp ih using 1
      funext x
      simp [add_smul,add_comm,add_left_comm]
  let X := fun (i : Fin n) (ω : Ω) => i.val • (S ω).1 + (S ω).2
  have hx (i : Fin n) : MeasurePreserving (X i) P μ :=
    measurePreserving_snd.comp ((shear i.val).comp hS)
  have pair (i j : Fin n) (h : i ≠ j) : MeasurePreserving (fun ω => (X i ω,X j ω)) P (μ.prod μ) := by
    have hne : (j.val : ℤ) - i.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h.symm))
    have hm : MeasurePreserving (fun x : T => ((j.val : ℤ)-i.val) • x) μ μ :=
      measurePreserving_pi _ _ (f := fun _ : Fin d => fun x : UnitAddCircle => ((j.val : ℤ)-i.val) • x)
        (fun _ => Measure.measurePreserving_zsmul _ hne)
    have hs : MeasurePreserving (fun ω => (X i ω,(S ω).1)) P (μ.prod μ) :=
      Measure.measurePreserving_swap.comp ((shear i.val).comp hS)
    have hu := (measurePreserving_prod_add μ μ).comp (((MeasurePreserving.id μ).prod hm).comp hs)
    convert hu using 1
    funext ω
    simp [X,sub_smul]
    abel
  let V := fun i => g ∘ X i
  have hv (i : Fin n) : Measurable (V i) := hg.comp (hx i).measurable
  have hlp (i : Fin n) : MemLp (V i) 2 P := MemLp.of_bound (hv i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  have hind : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (fun i j => IndepFun (V i) (V j) P) := by
    intro i _ j _ hij
    have hi : IndepFun (X i) (X j) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (hx i).measurable.aemeasurable
        (hx j).measurable.aemeasurable,(hx i).map_eq,(hx j).map_eq]
      exact (pair i j hij).map_eq
    exact hi.comp hg hg
  have var : variance (∑ i, V i) P ≤ (n : ℝ) := by
    rw [IndepFun.variance_sum (fun i _ => hlp i) hind]
    have hv1 (i : Fin n) : variance (V i) P ≤ 1 := by
      have h := variance_le_sq_of_bounded (a := -1) (b := 1)
        (Filter.Eventually.of_forall fun ω => abs_le.mp (hb (X i ω))) (hv i).aemeasurable (μ := P)
      norm_num at h
      exact h
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv1 i)
  let W := fun ω => (n : ℝ)⁻¹ * (∑ i, V i) ω
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : MemLp W 2 P := (memLp_finsetSum' Finset.univ (fun i _ => hlp i)).const_mul _
  have hvw : variance W P ≤ 1 / (n : ℝ) := by
    unfold W
    rw [variance_const_mul]
    refine (mul_le_mul_of_nonneg_left var (sq_nonneg _)).trans_eq ?_
    field_simp
  have hm (i : Fin n) : (∫ ω, V i ω ∂P) = ∫ x, g x ∂μ := by
    rw [← (hx i).map_eq,integral_map (hx i).measurable.aemeasurable hg.aestronglyMeasurable]
    rfl
  have he : (∫ ω, W ω ∂P) = ∫ x, g x ∂μ := by
    unfold W
    simp only [Finset.sum_apply]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hlp i).integrable (by norm_num))]
    simp [hm,hn'.ne']
  have hf : evariance W P ≤ ENNReal.ofReal (1/(n:ℝ)) := by
    rw [← ENNReal.ofReal_toReal (evariance_ne_top hw)]
    exact ENNReal.ofReal_le_ofReal hvw
  rw [evariance_eq_lintegral_ofReal, he] at hf
  simpa only [W,Finset.sum_apply,V,Function.comp_apply,X,μ,div_eq_inv_mul] using hf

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
              (G : Fin n → Streams d → ℝ),
              0 < n ∧
              (∀ y : Pt d, (∀ i, |y i| ≤ r + μ / (η / 2)) →
                ‖y - q (idx y)‖ ≤ s / (16 * Real.sqrt d)) ∧
              (∀ i, Measurable (G i) ∧
                (∫⁻ ω, ENNReal.ofReal ((G i ω - ∫ z, f (q i + s • z) ∂U d)^2) ∂streamLaw D)
                  ≤ ENNReal.ofReal (ζ / (128 * n))) ∧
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
  obtain ⟨C,k,hC,h⟩ := torus_ratio_programs
  refine ⟨C,k,hC,?_⟩
  intro d α η ζ μ hd hα hη hη' hζ hζ' hμ
  obtain ⟨P,E,hP,hE,hdet,hprog,hcost⟩ := h d α η ζ μ hd hα hη hη' hζ hζ' hμ
  refine ⟨P,E,hP,hE,hdet,?_,hcost⟩
  intro r hr f hf D inst hD
  obtain ⟨n,q,idx,g,p,N,hn,hp,hN,hsize,hgrid,hg,hout⟩ := hprog r hr f hf D hD
  let S := fun ω : Streams d =>
    ((fun i : Fin d => ((ω.2.1 i.val : ℝ) : UnitAddCircle)),
     (fun i : Fin d => ((ω.2.1 (d+i.val) : ℝ) : UnitAddCircle)))
  have hS := seed_law D
  let s := sParam d (α*r) r
  let T := Fin d → UnitAddCircle
  let z := fun (ω : Streams d) (j : Fin N) => j.val • (S ω).1 + (S ω).2
  let avg := fun (v : T → ℝ) (ω : Streams d) => (∑ j, v (z ω j)) / N
  let G := fun i ω => avg (g i) ω / avg (fun x => |g i x|) ω
  refine ⟨n,q,idx,G,hn,hgrid,?_,hout⟩
  intro i
  obtain ⟨hgi,hb,habs,hmean⟩ := hg i
  have mav (v : T → ℝ) (hv : Measurable v) : Measurable (avg v) := by
    have hms := hS.measurable
    unfold avg z
    fun_prop
  let A := avg (g i)
  let B := avg (fun x => |g i x|)
  let u := ∫ w, f (q i + s • w) ∂U d
  have ma : Measurable A := mav _ hgi
  have mb : Measurable B := mav _ hgi.abs
  refine ⟨ma.div mb,?_⟩
  let Q := streamLaw D
  let : IsProbabilityMeasure Q := by unfold Q streamLaw; infer_instance
  let X := fun ω => ENNReal.ofReal ((A ω - p*u)^2)
  let Y := fun ω => ENNReal.ofReal ((B ω - p)^2)
  have mx : Measurable X := ((ma.sub measurable_const).pow_const 2).ennreal_ofReal
  have my : Measurable Y := ((mb.sub measurable_const).pow_const 2).ennreal_ofReal
  have hx : (∫⁻ ω, X ω ∂Q) ≤ ENNReal.ofReal (1/(N:ℝ)) := by
    have ht := seed_mse Q d N hN S hS (g i) hgi hb
    rw [hmean] at ht
    exact ht
  have hy : (∫⁻ ω, Y ω ∂Q) ≤ ENNReal.ofReal (1/(N:ℝ)) := by
    have ht := seed_mse Q d N hN S hS (fun x => |g i x|) hgi.abs (fun x => by simpa using hb x)
    rw [habs] at ht
    exact ht
  have point (ω : Streams d) :
      ENNReal.ofReal ((G i ω - u)^2) ≤ ENNReal.ofReal (2/p^2) * (X ω + Y ω) := by
    have hAB : |A ω| ≤ B ω := by
      unfold A B avg
      rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ N by positivity)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hB := (abs_nonneg _).trans hAB
    have hG : |G i ω| ≤ 1 ∧ G i ω * B ω = A ω := by
      change |A ω / B ω| ≤ 1 ∧ A ω / B ω * B ω = A ω
      rcases hB.eq_or_lt with h0|h0
      · have hA := abs_nonpos_iff.mp (hAB.trans h0.ge)
        simp [hA]
      rw [abs_div,abs_of_pos h0]
      exact ⟨(div_le_one h0).mpr hAB,div_mul_cancel₀ _ h0.ne'⟩
    unfold X Y
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : p * (G i ω - u) = (A ω - p*u) - G i ω * (B ω - p) := by linarith [hG.2]
    have hsq : (G i ω * (B ω - p))^2 ≤ (B ω - p)^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_abs (G i ω),hG.1,abs_nonneg (G i ω)])
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,← mul_pow,he]
    nlinarith only [hsq,sq_nonneg ((A ω - p*u) + G i ω * (B ω - p))]
  refine (lintegral_mono (μ := Q) point).trans ?_
  rw [lintegral_const_mul _ (show Measurable (fun a => X a + Y a) from mx.add my),lintegral_add_left mx]
  refine (mul_le_mul_right (add_le_add hx hy) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  linarith
