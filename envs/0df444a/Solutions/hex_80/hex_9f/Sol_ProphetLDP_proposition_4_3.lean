-- Prove2me | solution 1 for ProphetLDP.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:38:02.881627+00:00
-- url     : https://prove2.me/submissions/1873935b-21c9-4c11-9969-65fece892fec

import Definitions.hex_2e.hex_86.Def_ProphetLDP_L
import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq
open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal
private lemma mixture {t : ℝ≥0 → ℝ} {E : ℝ} (he : 1 ≤ E)
    (ht : ∀ x, t x ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ x y, t x ≤ E*t y) (hv : ∀ x y, 1-t x ≤ E*(1-t y)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A+B+C = 1 ∧
      ∀ x, A+C*(1/(1+E)) ≤ t x ∧ t x ≤ A+C*(E/(1+E)) := by
  let a := ⨅ x, t x
  let b := ⨆ x, t x
  have hbnd : BddAbove (Set.range t) := ⟨1, by rintro _ ⟨x,rfl⟩; exact (ht x).2⟩
  have habnd : BddBelow (Set.range t) := ⟨0, by rintro _ ⟨x,rfl⟩; exact (ht x).1⟩
  have ha x : a ≤ t x := ciInf_le habnd x
  have hb x : t x ≤ b := le_ciSup hbnd x
  have hab : a ≤ b := (ha 0).trans (hb 0)
  have h0 : 0 ≤ a := le_ciInf fun x => (ht x).1
  have h1 : b ≤ 1 := ciSup_le fun x => (ht x).2
  have hE : 0 < E := by linarith
  have hba : b ≤ E*a := by
    apply ciSup_le
    intro x
    rw [mul_comm,← div_le_iff₀ hE]
    exact le_ciInf fun y => (div_le_iff₀ hE).mpr (by simpa [mul_comm] using hu x y)
  have hba' : 1-a ≤ E*(1-b) := by
    have hxy (x : ℝ≥0) : b ≤ 1-(1-t x)/E := by
      apply ciSup_le
      intro y
      have hd := (div_le_iff₀ hE).mpr (by simpa [mul_comm] using hv x y : 1-t x ≤ (1-t y)*E)
      linarith
    have ha' : 1-E*(1-b) ≤ a := by
      apply le_ciInf
      intro x
      have hd : (1-t x)/E ≤ 1-b := by linarith [hxy x]
      have := (div_le_iff₀ hE).mp hd
      linarith
    linarith
  rcases eq_or_lt_of_le he with e|e
  · subst E
    refine ⟨a,1-a,0,h0,by linarith,le_rfl,by ring,?_⟩
    intro x
    simp only [zero_mul,add_zero]
    exact ⟨ha x,(hb x).trans (by linarith)⟩
  · let d := (b-a)/(E-1)
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (by linarith)
    have hde : d*(E-1) = b-a := div_mul_cancel₀ _ (by linarith)
    refine ⟨a-d,1-b-d,d*(1+E),by nlinarith,by nlinarith,
      mul_nonneg hd (by linarith),by nlinarith,?_⟩
    intro x
    have hq : d*(1+E)*(1/(1+E)) = d := by field_simp
    have hp : d*(1+E)*(E/(1+E)) = d*E := by field_simp
    rw [hq,hp]
    constructor <;> nlinarith [ha x,hb x]

open Classical in
private lemma scalar_bound {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (he : 0 ≤ ε) (F : Measure ℝ≥0)
    (hF : IsValueLaw F) (Q : Kernel ℝ≥0 Ω) (hQ : IsLDP ε Q) (D : Set Ω) (hD : MeasurableSet D)
    (w : ℝ≥0) :
    (∫⁻ p : ℝ≥0 × Ω, if p.2 ∈ D then (p.1 : ℝ≥0∞) else w ∂(F ⊗ₘ Q)) ≤
      max (max (mean F) (w : ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F) := by
  haveI : IsProbabilityMeasure F := hF.1
  haveI : IsMarkovKernel Q := hQ.1
  let t := fun x => (Q x).real D
  let E := Real.exp ε
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr he
  have ht x : t x ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg,by simpa [t] using (measureReal_mono (μ := Q x) (Set.subset_univ D))⟩
  have hp (s : Set Ω) (hs : MeasurableSet s) (x y : ℝ≥0) :
      (Q x).real s ≤ E*(Q y).real s := by
    have h := ENNReal.toReal_mono (by finiteness) (hQ.2 x y s hs)
    simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,E] using h
  obtain ⟨A,B,C,hA,hB,hC,hsum,hbounds⟩ := mixture hE ht (hp D hD) (fun x y => by
    simpa [t,measureReal_compl hD] using hp Dᶜ hD.compl x y)
  let p := E/(1+E)
  let q := 1/(1+E)
  have hE0 : 0 < E := Real.exp_pos _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp' : 0 ≤ p := by dsimp [p]; positivity
  have hpq : p+q=1 := by dsimp [p,q]; field_simp; ring
  have aux (x : ℝ≥0) :
      t x*x + (1-t x)*w ≤ A*x + B*w + C*(p*max (x:ℝ) w + q*min (x:ℝ) w) := by
    obtain ⟨hlo,hhi⟩ := hbounds x
    change A+C*q ≤ t x at hlo
    change t x ≤ A+C*p at hhi
    have hBw : B = 1-A-C := by linarith
    have hq' : q=1-p := by linarith
    rw [hBw,hq']
    rcases le_total (x:ℝ) w with h|h
    · rw [max_eq_right h,min_eq_left h]
      rw [hq'] at hlo
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h)]
  let A' := ENNReal.ofReal A
  let B' := ENNReal.ofReal B
  let C' := ENNReal.ofReal C
  have hsum' : A'+B'+C'=1 := by
    dsimp [A',B',C']; rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB) hC,hsum,ENNReal.ofReal_one]
  have hf (x : ℝ≥0) : (∫⁻ z, if z ∈ D then (x : ℝ≥0∞) else w ∂Q x) ≤
      A'*x+B'*w+C'*phi ε x w := by
    change (∫⁻ z, D.piecewise (fun _ => (x : ℝ≥0∞)) (fun _ => (w : ℝ≥0∞)) z ∂Q x) ≤ _
    rw [lintegral_piecewise hD]
    simp only [setLIntegral_const]
    have hr := ENNReal.ofReal_le_ofReal (aux x)
    have h0 := (ht x).1
    have h1 := sub_nonneg.mpr (ht x).2
    have hφ : 0 ≤ p * max (x:ℝ) w + q * min (x:ℝ) w :=
      add_nonneg (mul_nonneg hp' (le_max_of_le_left x.2)) (mul_nonneg hq (le_min x.2 w.2))
    erw [ENNReal.ofReal_add (mul_nonneg h0 x.2) (mul_nonneg h1 w.2),
      ENNReal.ofReal_add (add_nonneg (mul_nonneg hA x.2) (mul_nonneg hB w.2)) (mul_nonneg hC hφ),
      ENNReal.ofReal_add (mul_nonneg hA x.2) (mul_nonneg hB w.2),
      ENNReal.ofReal_mul h0,ENNReal.ofReal_mul h1,ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hB,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_add (mul_nonneg hp' (le_max_of_le_left x.2)) (mul_nonneg hq (le_min x.2 w.2)),
      ENNReal.ofReal_mul hp',ENNReal.ofReal_mul hq] at hr
    have hc : 1-t x = (Q x).real Dᶜ := by simp [t,measureReal_compl hD]
    rw [hc,ofReal_measureReal,ofReal_measureReal] at hr
    simpa [A',B',C',phi,E,p,q,mul_comm] using hr
  let M := max (max (mean F) (w : ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F)
  rw [Measure.lintegral_compProd (f := fun p : ℝ≥0 × Ω => if p.2 ∈ D then (p.1 : ℝ≥0∞) else w)
    (Measurable.ite (measurable_snd hD) (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const)]
  calc
    _ ≤ _ := lintegral_mono hf
    _ = A'*mean F + B'*w + C'*(∫⁻ x, phi ε x w ∂F) := by
      rw [lintegral_add_left (by fun_prop),lintegral_add_right _ measurable_const,
        lintegral_const_mul _ measurable_coe_nnreal_ennreal,lintegral_const_mul' C' _ ENNReal.ofReal_ne_top]
      simp [mean]
    _ ≤ A'*M+B'*M+C'*M := by
      have h1 : mean F ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : (w : ℝ≥0∞) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have h3 : (∫⁻ x, phi ε x w ∂F) ≤ M := le_max_right _ _
      gcongr
    _ = _ := by rw [← add_mul,← add_mul,hsum',one_mul]

private def mix (p x w : ℝ) := p*max x w+(1-p)*min x w
private noncomputable def ev (F : Measure ℝ≥0) := ∫ x, (x:ℝ) ∂F
private noncomputable def val (p : ℝ) (F : Measure ℝ≥0) (w : ℝ) :=
  max (max (ev F) w) (∫ x, mix p x w ∂F)

private lemma int_input (F : Measure ℝ≥0) (hF : IsValueLaw F) : Integrable (fun x : ℝ≥0 => (x:ℝ)) F := by
  refine ⟨(by fun_prop : Measurable fun x : ℝ≥0 => (x:ℝ)).aestronglyMeasurable,?_⟩
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hF.2.lt_top

private lemma int_mix (F : Measure ℝ≥0) (hF : IsValueLaw F) (p w : ℝ) :
    Integrable (fun x : ℝ≥0 => mix p x w) F := by
  haveI : IsProbabilityMeasure F := hF.1
  exact (((int_input F hF).sup (integrable_const w)).const_mul p).add
    (((int_input F hF).inf (integrable_const w)).const_mul _)

private lemma mix_nn {p x w : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    0 ≤ mix p x w := add_nonneg (mul_nonneg hp.1 (le_max_of_le_left hx))
      (mul_nonneg (sub_nonneg.mpr hp.2) (le_min hx hw))

private lemma phi_real (ε : ℝ) (x w : ℝ≥0) :
    ENNReal.ofReal (mix (Real.exp ε/(1+Real.exp ε)) x w) = phi ε x w := by
  let p := Real.exp ε/(1+Real.exp ε)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 1-p=1/(1+Real.exp ε) := by dsimp [p]; field_simp; ring
  have hq0 : 0 ≤ 1/(1+Real.exp ε) := by positivity
  change ENNReal.ofReal (p*max (x:ℝ) w+(1-p)*min (x:ℝ) w) = _
  erw [hq,ENNReal.ofReal_add (mul_nonneg hp (le_max_of_le_left x.2)) (mul_nonneg hq0 (le_min x.2 w.2)),
    ENNReal.ofReal_mul hp,ENNReal.ofReal_mul hq0]
  rcases le_total x w with h|h <;> simp [phi,p,h,show ((x:ℝ) ≤ w) ↔ x ≤ w from Iff.rfl,
    show ((w:ℝ) ≤ x) ↔ w ≤ x from Iff.rfl]

private lemma val_real (ε : ℝ) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0) :
    ENNReal.ofReal (val (Real.exp ε/(1+Real.exp ε)) F w) =
      max (max (mean F) (w:ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F) := by
  let p := Real.exp ε/(1+Real.exp ε)
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [p]; positivity,
    (div_le_one (by positivity)).mpr (by linarith)⟩
  have hm : ENNReal.ofReal (ev F) = mean F := by
    rw [ev,ofReal_integral_eq_lintegral_ofReal (int_input F hF) (ae_of_all _ fun x => x.2)]
    simp [mean]
  have hφ := ofReal_integral_eq_lintegral_ofReal (int_mix F hF p w)
    (ae_of_all _ fun x => mix_nn hp x.2 w.2)
  change ENNReal.ofReal (val p F w) = _
  rw [val,ENNReal.ofReal_max,ENNReal.ofReal_max,hm,hφ]
  simp only [ENNReal.ofReal_coe_nnreal]
  congr 1
  exact lintegral_congr fun x => phi_real ε x w

private lemma int_Xpair {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0) (hF : IsValueLaw F)
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] :
    Integrable (fun z : ℝ≥0 × Ω => (z.1:ℝ)) (F ⊗ₘ Q) := by
  haveI : IsProbabilityMeasure F := hF.1
  have h : MeasurePreserving Prod.fst (F ⊗ₘ Q) F := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact h.integrable_comp_of_integrable (int_input F hF)

private lemma posterior_option {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (he : 0 ≤ ε)
    (F : Measure ℝ≥0) (hF : IsValueLaw F) (Q : Kernel ℝ≥0 Ω) (hQ : IsLDP ε Q)
    (w : ℝ) (hw : 0 ≤ w) :
    (∫ z, max (posteriorMean F Q z) w ∂(F ⊗ₘ Q)) ≤ val (Real.exp ε/(1+Real.exp ε)) F w := by
  classical
  haveI : IsProbabilityMeasure F := hF.1
  haveI : IsMarkovKernel Q := hQ.1
  let μ := F ⊗ₘ Q
  let Y := posteriorMean F Q
  let m : MeasurableSpace (ℝ≥0 × Ω) := MeasurableSpace.comap Prod.snd inferInstance
  letI : MeasurableSpace (ℝ≥0 × Ω) := Prod.instMeasurableSpace
  have hY : Measurable[m] Y := stronglyMeasurable_condExp.measurable
  let B := {z | w ≤ Y z}
  have hm : m ≤ inferInstanceAs (MeasurableSpace (ℝ≥0 × Ω)) := measurable_snd.comap_le
  have hB : MeasurableSet[m] B := by letI := m; exact measurableSet_le measurable_const hY
  obtain ⟨D,hD,hd⟩ := (show MeasurableSet[m] B from hB)
  have hsel : ∀ z : ℝ≥0 × Ω, z.2 ∈ D ↔ w ≤ Y z := fun z => Set.ext_iff.mp hd z
  let w' : ℝ≥0 := ⟨w,hw⟩
  have hup := scalar_bound ε he F hF Q hQ D hD w'
  rw [← val_real ε F hF w'] at hup
  apply (ENNReal.ofReal_le_ofReal_iff (le_trans hw ((le_max_right _ _).trans (le_max_left _ _)))).mp
  apply le_trans _ hup
  let f := fun z : ℝ≥0 × Ω => if z.2 ∈ D then (z.1:ℝ) else w
  have hf : Integrable f μ := Integrable.piecewise (measurable_snd hD) (int_Xpair F hF Q).integrableOn (integrable_const _).integrableOn
  have heq : (∫ z, max (Y z) w ∂μ) = ∫ z, f z ∂μ := by
    have hmax : (fun z => max (Y z) w) = B.piecewise Y (fun _ => w) := by
      funext z
      by_cases h : w ≤ Y z <;> simp [B,Set.piecewise,h,le_of_not_ge]
    have hiY : Integrable Y μ := integrable_condExp
    erw [hmax,integral_piecewise (hm _ hB) hiY.integrableOn (integrable_const _).integrableOn]
    change _ = ∫ z, (Prod.snd ⁻¹' D).piecewise (fun z : ℝ≥0 × Ω => (z.1:ℝ)) (fun _ => w) z ∂μ
    erw [integral_piecewise (measurable_snd hD) (int_Xpair F hF Q).integrableOn (integrable_const _).integrableOn,
      hd,setIntegral_condExp hm (int_Xpair F hF Q) hB]
  change ENNReal.ofReal (∫ z, max (Y z) w ∂μ) ≤ _
  rw [heq,ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun z => by dsimp [f]; split <;> first | exact z.1.2 | exact hw)]
  exact le_of_eq (lintegral_congr fun z => by dsimp [f]; split <;> simp_all [w',ENNReal.ofReal,Real.toNNReal,hw] <;> congr 1)

private lemma markovR (ε : ℝ) (F : Measure ℝ≥0) (w : ℝ≥0∞) : IsMarkovKernel (R ε F w) := by
  have hb (p : ℝ≥0∞) (hp : p ≤ 1) : IsProbabilityMeasure (bern p) := by
    constructor
    simp [bern, add_tsub_cancel_of_le hp]
  unfold R
  split
  · unfold rr
    have h (x : ℝ) (hx : x ≤ 1+Real.exp ε) :
        IsProbabilityMeasure (bern (ENNReal.ofReal (x/(1+Real.exp ε)))) :=
      hb _ (by simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by positivity : 0 < 1 + Real.exp ε)).mpr hx))
    haveI := h (Real.exp ε) (by linarith)
    haveI := h 1 (by linarith [Real.exp_pos ε])
    infer_instance
  · split <;> infer_instance

private lemma step_pay (ε : ℝ) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0∞) :
    (∫⁻ x, ∫⁻ b : Bool, if b then (x : ℝ≥0∞) else w ∂(R ε F w x) ∂F) =
    max (max (mean F) w) (∫⁻ x, phi ε x w ∂F) := by
  haveI : IsProbabilityMeasure F := hF.1
  unfold R
  split
  next h =>
    rw [max_eq_right h]
    apply lintegral_congr
    intro x
    have he := Real.exp_pos ε
    let p := Real.exp ε / (1 + Real.exp ε)
    let q := 1 / (1 + Real.exp ε)
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hpq : p + q = 1 := by dsimp [p,q]; field_simp; ring
    have hsum : ENNReal.ofReal p + ENNReal.ofReal q = 1 := by rw [← ENNReal.ofReal_add hp hq, hpq]; simp
    have hc₁ : 1 - ENNReal.ofReal p = ENNReal.ofReal q := by rw [← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have hc₂ : 1 - ENNReal.ofReal q = ENNReal.ofReal p := by rw [← hsum, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    simp only [p,q,one_div] at hc₁ hc₂
    unfold rr phi
    simp only [Kernel.piecewise_apply, Set.mem_setOf_eq]
    by_cases h : w ≤ (x : ℝ≥0∞)
    · simp [h, Kernel.const_apply, bern, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, hc₁]
    · have hx := le_of_not_ge h
      simp [h, hx, Kernel.const_apply, bern, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, hc₂, add_comm]
  next h =>
    split
    next h' =>
      have h1 := (le_max_left _ _).trans h'.le
      have h2 := (le_max_right _ _).trans h'.le
      rw [max_eq_left h1, max_eq_left h2]
      simp [Kernel.const_apply, mean]
    next h' =>
      push_neg at h h'
      have hm : mean F ≤ w := by grind
      have hφ : (∫⁻ x, phi ε x w ∂F) ≤ w := by grind
      simp [Kernel.const_apply, max_eq_right hm, max_eq_left hφ]

private lemma privacy (ε : ℝ) (he : 0 ≤ ε) (F : Measure ℝ≥0) (w : ℝ≥0∞) : IsLDP ε (R ε F w) := by
  have he1 := Real.one_le_exp_iff.mpr he
  let E := ENNReal.ofReal (Real.exp ε)
  let p := ENNReal.ofReal (Real.exp ε / (1+Real.exp ε))
  let q := ENNReal.ofReal (1 / (1+Real.exp ε))
  have hE : 1 ≤ E := by simpa [E] using ENNReal.ofReal_le_ofReal he1
  have he0 := Real.exp_pos ε
  have hp : p=E*q := by
    dsimp [p,E,q]; rw [← ENNReal.ofReal_mul he0.le]; congr 1; ring
  have hsum : p+q=1 := by
    dsimp [p,q]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← ENNReal.ofReal_one]; congr 1; field_simp; ring
  have hqp : q ≤ p := by rw [hp]; simpa using mul_le_mul_left hE q
  have hlow : 1-p=q := by rw [← hsum,ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have hhigh : 1-q=p := by rw [← hsum,ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  refine ⟨markovR _ _ _, fun x y S hS => ?_⟩
  have same (z : ℝ≥0∞) : z ≤ E*z := by simpa using mul_le_mul_left hE z
  unfold R
  split
  · unfold rr
    simp only [Kernel.piecewise_apply,Set.mem_setOf_eq]
    change (if _ then Kernel.const ℝ≥0 (bern p) x else Kernel.const ℝ≥0 (bern q) x) S ≤
      E*(if _ then Kernel.const ℝ≥0 (bern p) y else Kernel.const ℝ≥0 (bern q) y) S
    have hb (a b : ℝ≥0∞) (h1 : a ≤ E*b) (h2 : 1-a ≤ E*(1-b)) :
        bern a S ≤ E*bern b S := by
      simp only [bern,Measure.add_apply,Measure.smul_apply,smul_eq_mul,mul_add,←mul_assoc]
      exact add_le_add (mul_le_mul_left h1 _) (mul_le_mul_left h2 _)
    split <;> split
    · exact same _
    · exact hb p q hp.le (by rw [hlow,hhigh]; exact hqp.trans (same _))
    · exact hb q p (hqp.trans (same _)) (by rw [hlow,hhigh,hp])
    · exact same _
  · split <;> exact same _
private lemma bit_reward (w : ℝ≥0) (F : Measure ℝ≥0) (hF : IsValueLaw F) (Q : Kernel ℝ≥0 Bool) [IsMarkovKernel Q] :
    (∫⁻ x, ∫⁻ b : Bool, if b then (x : ℝ≥0∞) else w ∂Q x ∂F) ≤
      ∫⁻ z, max (w : ℝ≥0∞) (ENNReal.ofReal (posteriorMean F Q z)) ∂(F ⊗ₘ Q) := by
  classical
  haveI : IsProbabilityMeasure F := hF.1
  let μ := F ⊗ₘ Q
  let m := MeasurableSpace.comap (Prod.snd : ℝ≥0 × Bool → Bool) inferInstance
  letI : MeasurableSpace (ℝ≥0 × Bool) := Prod.instMeasurableSpace
  let B := {z : ℝ≥0 × Bool | z.2 = true}
  have hB : MeasurableSet[m] B := ⟨{true},measurableSet_singleton _,rfl⟩
  have hm : m ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have h0 : 0 ≤ᵐ[μ] (fun z : ℝ≥0 × Bool => (z.1:ℝ)) := ae_of_all _ fun z => z.1.2
  let Y := posteriorMean F Q
  have hY : Integrable Y μ := integrable_condExp
  have hY0 : 0 ≤ᵐ[μ] Y := condExp_nonneg h0
  have he : (∫⁻ z in B, (z.1 : ℝ≥0∞) ∂μ) = ∫⁻ z in B, ENNReal.ofReal (Y z) ∂μ := by
    have hx := ofReal_integral_eq_lintegral_ofReal (int_Xpair F hF Q).integrableOn (ae_restrict_of_ae h0 (s := B))
    have hy := ofReal_integral_eq_lintegral_ofReal (hY.integrableOn (s := B)) (ae_restrict_of_ae hY0)
    rw [← hy]
    erw [setIntegral_condExp hm (int_Xpair F hF Q) hB]
    simpa using hx.symm
  let g (z : ℝ≥0 × Bool) := if z.2 then (z.1:ℝ≥0∞) else w
  have hg : Measurable g := Measurable.ite (hm _ hB) (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const
  change (∫⁻ x, ∫⁻ b, g (x,b) ∂Q x ∂F) ≤ _
  rw [← Measure.lintegral_compProd hg]
  change (∫⁻ z, B.piecewise (fun z => (z.1 : ℝ≥0∞)) (fun _ => (w:ℝ≥0∞)) z ∂μ) ≤ _
  rw [lintegral_piecewise (hm _ hB), he, ← lintegral_piecewise (hm _ hB)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ B <;> simp [Set.piecewise,hz,Y]


private lemma integral_option (F : Measure ℝ≥0) (hF : IsValueLaw F) {Ω : Type*} [MeasurableSpace Ω]
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] (w : ℝ≥0) :
    J F Q w = ENNReal.ofReal (∫ z, max (posteriorMean F Q z) (w:ℝ) ∂(F ⊗ₘ Q)) := by
  haveI : IsProbabilityMeasure F := hF.1
  have hi : Integrable (posteriorMean F Q) (F ⊗ₘ Q) := integrable_condExp
  erw [ofReal_integral_eq_lintegral_ofReal (hi.sup (integrable_const (w:ℝ))) (ae_of_all _ fun x => w.2.trans (le_max_right _ _))]
  simp [J,ENNReal.ofReal_max,Pi.sup_apply]

theorem solution (ε : ℝ) (he : 0 ≤ ε) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0) :
    IsLDP ε (R ε F w) ∧
      oneStepSup ε F w = J F (R ε F w) w ∧
      J F (R ε F w) w = max (max (mean F) (w : ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F) := by
  have hQ := privacy ε he F w
  haveI := hQ.1
  let b := max (max (mean F) (w : ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F)
  have hb {Ω : Type} [MeasurableSpace Ω] (Q : Kernel ℝ≥0 Ω) (h : IsLDP ε Q) : J F Q w ≤ b := by
    haveI := h.1
    apply le_of_eq_of_le (integral_option F hF Q w) _
    apply le_trans (ENNReal.ofReal_le_ofReal (posterior_option ε he F hF Q h w w.2))
    exact (val_real ε F hF w).le
  have hR : b ≤ J F (R ε F w) w := by
    apply le_trans (step_pay ε F hF w).ge
    simpa [J,max_comm] using bit_reward w F hF (R ε F w)
  have hS : oneStepSup ε F w ≤ b := iSup_le fun _ => iSup_le fun _ => iSup_le fun Q => iSup_le fun h => hb Q h
  exact ⟨hQ, le_antisymm (hS.trans hR) (le_iSup_of_le Bool (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le hQ le_rfl)))),
    le_antisymm (hb _ hQ) hR⟩
