-- Prove2me | solution 1 for ExPostPrivacy.laplace_terminal_weight
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:12:00.346258+00:00
-- url     : https://prove2.me/submissions/37d8eeda-e117-4798-ac46-6b9e99a8ff37

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset ExPostPrivacy
open scoped ENNReal NNReal

private theorem push_weight {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (fun x => g (f x))).map f = (μ.map f).withDensity g := by
  refine Measure.ext_of_lintegral _ (fun φ hφ => ?_)
  have hu : Measurable (fun x => φ (f x)) := hφ.comp hf
  have hv : Measurable (fun x => g (f x)) := hg.comp hf
  rw [lintegral_map hφ hf,lintegral_withDensity_eq_lintegral_mul _ hv hu,
    lintegral_withDensity_eq_lintegral_mul _ hg hφ,lintegral_map (hg.mul hφ) hf]
  rfl

private theorem lap_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-|x| / t) / (2*t)) := by
  apply Integrable.div_const
  have h : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Iic 0) := by
    apply (integrableOn_exp_mul_Iic (inv_pos.mpr ht) 0).congr_fun _ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg,div_eq_mul_inv,mul_comm]
  have k : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht)) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hx),div_eq_mul_inv,neg_mul,neg_mul,mul_comm]
  simpa using h.union k

private noncomputable def density {d : ℕ} (t : ℝ) (z : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-taxicab z / t) / (2*t)^d)

private theorem density_meas {d : ℕ} (t : ℝ) : Measurable (density (d := d) t) := by
  unfold density taxicab
  fun_prop

private theorem lap_product (d : ℕ) (t : ℝ) (ht : 0 < t) :
    Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t) =
      (volume : Measure (Vec d)).withDensity (density t) := by
  let f := fun x : ℝ => Real.exp (-|x| / t) / (2*t)
  have hf (x : ℝ) : 0 ≤ f x := by unfold f; positivity
  have hprod (x : Vec d) : density t x = ENNReal.ofReal (∏ i, f (x i)) := by
    simp only [density, taxicab, f, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hi : SigmaFinite (PrivLearn.Generic.laplace t) := by
    unfold PrivLearn.Generic.laplace
    infer_instance
  change _ = (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity (density t)
  apply Measure.pi_eq
  intro S hS
  have hint (i : Fin d) : Integrable f (volume.restrict (S i)) := (lap_integrable t ht).restrict
  have hc (i : Fin d) : PrivLearn.Generic.laplace t (S i) = ENNReal.ofReal (∫ x in S i, f x) := by
    rw [PrivLearn.Generic.laplace, withDensity_apply _ (hS i),
      ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ hf)]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),Measure.restrict_pi_pi]
  simp_rw [hprod,hc]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ => f) hint)
    (ae_of_all _ (fun x => Finset.prod_nonneg fun i _ => hf _)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => integral_nonneg hf

private noncomputable def lapWeight {d : ℕ} (t : ℝ) (a b z : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((taxicab (z-b) - taxicab (z-a))/t))

private theorem weight_meas {d : ℕ} (t : ℝ) (a b : Vec d) : Measurable (lapWeight t a b) := by
  unfold lapWeight taxicab
  fun_prop

private theorem lap_shift {d : ℕ} (t : ℝ) (ht : 0 < t) (a : Vec d) :
    (Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t)).map (fun z => a + z) =
      (volume : Measure (Vec d)).withDensity (fun z => density t (z-a)) := by
  rw [lap_product d t ht]
  have hm : Measurable (fun z => density t (z-a)) :=
    (density_meas t).comp (measurable_id.sub measurable_const)
  have h := push_weight (volume : Measure (Vec d)) (f := fun z => a+z) (by fun_prop) hm
  simpa [map_add_left_eq_self] using h

private theorem lap_tilt {d : ℕ} (t : ℝ) (ht : 0 < t) (a b : Vec d) :
    (Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t)).map (fun z => a + z) =
      ((Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t)).map (fun z => b + z)).withDensity
        (lapWeight t a b) := by
  have hm : Measurable (fun z => density t (z-b)) :=
    (density_meas t).comp (measurable_id.sub measurable_const)
  rw [lap_shift _ ht, lap_shift _ ht,← withDensity_mul _ hm (weight_meas _ _ _)]
  congr 1
  funext z
  rw [Pi.mul_apply,density,density,lapWeight, ← ENNReal.ofReal_mul (by positivity),
      div_mul_eq_mul_div, ← Real.exp_add,
      show -taxicab (z-b) / t + (taxicab (z-b) - taxicab (z-a)) / t = -taxicab (z-a)/t by ring]

private noncomputable def traceDiffs {d : ℕ} (n : ℕ) (w : Trace d) : Trace d :=
  fun j => if j < n then w (j+1) - w j else 0

private theorem traceDiffs_meas {d : ℕ} (n : ℕ) : Measurable (traceDiffs (d := d) n) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j < n
  · simp only [traceDiffs,if_pos h]
    fun_prop
  · simp only [traceDiffs,if_neg h]
    exact measurable_const

private theorem traceDiffs_indep {d : ℕ} {μ : Measure (Trace d)} {n : ℕ}
    (hi : iIndepFun (parts (d := d) n) μ) : IndepFun (traceDiffs n) (fun w => w n) μ := by
  let S := univ.erase (Fin.last n)
  let U := ({Fin.last n} : Finset (Fin (n+1)))
  have hdis : Disjoint S U := by simp [S,U]
  have hm (i : Fin (n+1)) : Measurable (parts (d := d) n i) := by
    unfold parts
    split_ifs <;> fun_prop
  let idx (j : ℕ) (h : j < n) : S :=
    ⟨⟨j,by omega⟩,mem_erase.mpr ⟨by intro h'; have := congrArg Fin.val h'; simp at this;omega,
      mem_univ _⟩⟩
  let f := fun (w : S → Vec d) j => if h : j < n then -w (idx j h) else (0 : Vec d)
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j < n
    · simp only [f,dif_pos h]
      fun_prop
    · simp only [f,dif_neg h]
      exact measurable_const
  let u : U := ⟨Fin.last n,mem_singleton_self _⟩
  have h := (hi.indepFun_finset S U hdis hm).comp hf (measurable_pi_apply u)
  have hh : f ∘ (fun w : Trace d => fun i : S => parts n i.val w) = traceDiffs n := by
    funext w j
    by_cases hj : j < n
    · simp [f,hj,idx,parts,hj.ne,traceDiffs]
    · simp [f,hj,traceDiffs]
  rw [hh] at h
  simpa only [Function.comp_def,u,parts,Fin.val_last,if_true] using h

private noncomputable def rebuild {d : ℕ} (n : ℕ) (p : Trace d × Vec d) : Trace d :=
  fun i => p.2 - ∑ j ∈ Ico (min i n) n, p.1 j

private theorem rebuild_meas {d : ℕ} (n : ℕ) : Measurable (rebuild (d := d) n) := by
  unfold rebuild
  fun_prop

private theorem rebuild_eq {d : ℕ} (w : Trace d) (n : ℕ) (a : Vec d) :
    rebuild n (traceDiffs n w, a + w n) = clip n (fun i => a + w i) := by
  funext i
  have hs : (∑ j ∈ Ico (min i n) n, traceDiffs n w j) = w n - w (min i n) := by
    calc
      _ = ∑ j ∈ Ico (min i n) n, (w (j+1) - w j) := by
        refine sum_congr rfl (fun j hj => ?_)
        exact if_pos (mem_Ico.mp hj).2
      _ = _ := by
        rw [sum_Ico_eq_sub _ (min_le_right i n),sum_range_sub,sum_range_sub]
        abel
  simp only [rebuild,hs,clip]
  abel

private theorem prefix_product {d : ℕ} {μ : Measure (Trace d)} [IsProbabilityMeasure μ]
    {n : ℕ} {t : ℝ} (hi : iIndepFun (parts (d := d) n) μ)
    (he : μ.map (fun w => w n) = Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t))
    (a : Vec d) :
    (shifted μ a).map (clip n) =
      ((μ.map (traceDiffs n)).prod ((Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t)).map
        (fun z => a + z))).map (rebuild n) := by
  have hm : Measurable (fun w : Trace d => a + w n) := by fun_prop
  have h := (traceDiffs_indep hi).comp measurable_id (show Measurable (fun z => a+z) by fun_prop)
  have hh : IndepFun (traceDiffs n) (fun w => a + w n) μ := h
  have hc : Measurable (clip (Y := Vec d) n) := by unfold clip;fun_prop
  rw [← he,Measure.map_map (by fun_prop) (show Measurable (fun w : Trace d => w n) by fun_prop)]
  change _ = ((μ.map (traceDiffs n)).prod (μ.map (fun w => a+w n))).map _
  rw [← hh.map_prod_eq_prod_map_map (traceDiffs_meas n).aemeasurable hm.aemeasurable,
    Measure.map_map (rebuild_meas n) ((traceDiffs_meas n).prodMk hm),shifted,Measure.map_map hc (by fun_prop)]
  congr 1
  funext w
  exact (rebuild_eq w n a).symm

theorem solution {d : ℕ} (μ : Measure (Trace d))
    [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) (ht : 0 < t)
    (hi : iIndepFun (parts (d := d) n) μ)
    (he : μ.map (fun w => w n) = Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t))
    (a b : Vec d) :
    (shifted μ a).map (clip n) = ((shifted μ b).map (clip n)).withDensity
      (fun y => ENNReal.ofReal (Real.exp ((taxicab (y n - b) - taxicab (y n - a)) / t))) := by
  have hν : IsFiniteMeasure (Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t)) := by
    rw [← he]
    infer_instance
  have hw : Measurable (fun y : Trace d => lapWeight t a b (y n)) :=
    (weight_meas _ _ _).comp (measurable_pi_apply n)
  rw [prefix_product hi he,prefix_product hi he,lap_tilt t ht a b,
    prod_withDensity_right (weight_meas _ _ _)]
  change _ = ((μ.map (traceDiffs n)).prod ((Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t)).map
        (fun z => b + z)) |>.map (rebuild n)).withDensity (fun y => lapWeight t a b (y n))
  rw [← push_weight _ (rebuild_meas n) hw]
  simp [rebuild]
