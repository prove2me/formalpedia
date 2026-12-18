-- Prove2me | solution 1 for ProphetLDP.private_prophet_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:40.912871+00:00
-- url     : https://prove2.me/submissions/d56296b5-1114-4144-ad00-103b247b9205

import Definitions.hex_2e.hex_86.Def_ProphetLDP_L
import Theorems.hex_38.hex_2f.Thm_ProphetLDP_theorem_4_4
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

private def profile (p a w : ℝ) := max a (p*(a+w))

private lemma val_step {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (F : Measure ℝ≥0) (hF : IsValueLaw F) (Y : S → ℝ) (hY : Integrable Y μ)
    (p w a : ℝ) (hp : 1/2 ≤ p) (hp' : p < 1) (hw : 0 ≤ w)
    (ha : val p F w ≤ a)
    (hopt : ∀ t, 0 ≤ t → (∫ z, max (Y z) t ∂μ) ≤ val p F t) :
    (∫ z, profile p (max a (Y z)) w ∂μ) ≤ profile p a (val p F w) := by
  haveI : IsProbabilityMeasure F := hF.1
  let b := val p F w
  have hb : b ≤ a := ha
  have hw' : w ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hm : ev F ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have h0 : 0 ≤ p := by linarith
  have hq : 0 < 1-p := by linarith
  have ha0 : 0 ≤ a := hw.trans (hw'.trans hb)
  have hrough (t : ℝ) (ht : a ≤ t) : val p F t ≤ max t (p*(t+b)) := by
    unfold val
    apply max_le (max_le ((hm.trans (hb.trans ht)).trans (le_max_left _ _)) (le_max_left _ _))
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ ∫ x : ℝ≥0, p*((x:ℝ)+t) ∂F := by
        apply integral_mono (int_mix F hF p t) (((int_input F hF).add (integrable_const t)).const_mul p)
        intro x
        dsimp [mix]
        rcases le_total (x:ℝ) t with h|h
        · rw [max_eq_right h,min_eq_left h]; nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) x.2]
        · rw [max_eq_left h,min_eq_right h]; nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (ha0.trans ht)]
      _ ≤ _ := by rw [integral_const_mul,integral_add (int_input F hF) (integrable_const _)]
                  simp [ev] at hm ⊢; nlinarith [mul_nonneg h0 (sub_nonneg.mpr hm)]
  have hslope : val p F a ≤ a+p*(b-w) := by
    have haw := hw'.trans hb
    have hadd : 0 ≤ p*(b-w) := mul_nonneg h0 (sub_nonneg.mpr hw')
    unfold val
    apply max_le (max_le (by linarith) (by linarith))
    calc
      _ ≤ ∫ x : ℝ≥0, mix p x w + p*(a-w) ∂F := by
        apply integral_mono (int_mix F hF p a) ((int_mix F hF p w).add (integrable_const _))
        intro x
        dsimp [mix]
        rcases le_total (x:ℝ) w with h|h
        · simp [max_eq_right h,min_eq_left h,max_eq_right (h.trans haw),min_eq_left (h.trans haw)]; ring_nf; rfl
        · rcases le_total (x:ℝ) a with h'|h'
          · rw [max_eq_right h',min_eq_left h',max_eq_left h,min_eq_right h]
            nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sub_nonneg.mpr h)]
          · rw [max_eq_left h',min_eq_right h',max_eq_left h,min_eq_right h]
            nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sub_nonneg.mpr haw)]
      _ ≤ _ := by
        rw [integral_add (int_mix F hF p w) (integrable_const _)]
        simp only [integral_const,probReal_univ,one_smul]
        have hu : (∫ x, mix p x w ∂F) ≤ b := le_max_right _ _
        nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hb)]
  let c := p*w/(1-p)
  have hc : (1-p)*c = p*w := by dsimp [c]; field_simp
  let t := max a c
  have ident (y : ℝ) : profile p (max a y) w = p*max y a+(1-p)*max y t := by
    have he : max y t = max (max y a) c := (max_assoc _ _ _).symm
    rw [he,max_comm a y]
    unfold profile
    rcases le_total c (max y a) with h|h
    · rw [max_eq_left h,max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h hq.le] : p*(max y a+w) ≤ max y a)]; ring
    · rw [max_eq_right h,max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h hq.le] : max y a ≤ p*(max y a+w))]; linarith
  simp_rw [ident]
  erw [integral_add ((hY.sup (integrable_const a)).const_mul _) ((hY.sup (integrable_const t)).const_mul _),
    integral_const_mul,integral_const_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hopt a ha0) h0)
    (mul_le_mul_of_nonneg_left (hopt t (ha0.trans (le_max_left _ _))) hq.le))
  rcases le_total c a with h|h
  · have ht : t=a := max_eq_left h
    rw [ht, show p*val p F a+(1-p)*val p F a = val p F a by ring]; exact hrough a le_rfl
  · have ht : t=c := max_eq_right h
    rw [ht]
    apply le_trans _ (le_max_right _ _)
    have hu := hrough c h
    rcases le_total (p*(c+b)) c with h'|h'
    · rw [max_eq_left h'] at hu
      nlinarith [mul_le_mul_of_nonneg_left hu hq.le,mul_le_mul_of_nonneg_left hslope h0,
        mul_nonneg (mul_nonneg h0 hq.le) (sub_nonneg.mpr hw')]
    · rw [max_eq_right h'] at hu
      nlinarith [mul_le_mul_of_nonneg_left hu hq.le,mul_le_mul_of_nonneg_left hslope h0,
        congrArg (fun x => p*x) hc]

private noncomputable def peak : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _+1, y => max (y 0) (peak (fun i => y i.succ))

private lemma peak_int {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {n : ℕ} (Y : Fin n → S → ℝ) (hi : ∀ j, Integrable (Y j) μ) :
    Integrable (fun x => peak (fun j => Y j x)) μ := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih => exact (hi 0).sup (ih (fun i => Y i.succ) (fun i => hi i.succ))

private lemma peak_prop {S : Type*} [MeasurableSpace S] {n : ℕ}
    (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)] (Y : Fin n → S → ℝ)
    (hi : ∀ i, Integrable (Y i) (μ i))
    (p : ℝ) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hstep : ∀ (i : Fin n) (a : ℝ), v i.val ≤ a →
      (∫ z, profile p (max a (Y i z)) (v (i.val+1)) ∂μ i) ≤ profile p a (v i.val))
    (hmono : ∀ i : Fin n, v (i.val+1) ≤ v i.val) (a : ℝ) (ha : v 0 ≤ a) :
    (∫ z, max a (peak (fun i => Y i (z i))) ∂Measure.pi μ) ≤ profile p a (v 0) := by
  induction n generalizing a v with
  | zero =>
    simpa [profile,peak,max_eq_left ((hv 0).trans ha)] using (le_max_left a (p*(a+v 0)))
  | succ n ih =>
    let ν : Fin n → Measure S := fun i => μ i.succ
    haveI (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    let T (z : Fin n → S) := peak (fun i => Y i.succ (z i))
    have ht : Integrable T (Measure.pi ν) := peak_int _ fun i => (measurePreserving_eval ν i).integrable_comp_of_integrable (hi i.succ)
    let f := fun z : S × (Fin n → S) => max (max a (Y 0 z.1)) (T z.2)
    have hf : Integrable f ((μ 0).prod (Measure.pi ν)) :=
      ((integrable_const a).sup ((hi 0).comp_fst (Measure.pi ν))).sup (ht.comp_snd (μ 0))
    have hm : Integrable (fun z => profile p (max a (Y 0 z)) (v 1)) (μ 0) :=
      let h := (integrable_const a).sup (hi 0)
      h.sup ((h.add (integrable_const _)).const_mul _)
    apply le_trans _ (hstep 0 a ha)
    calc
      _ = ∫ z, f z ∂(μ 0).prod (Measure.pi ν) := by
        have he := (measurePreserving_piFinSuccAbove μ 0).integral_comp' (g := f)
        simp [f,T,peak,ν,MeasurableEquiv.piFinSuccAbove,Fin.zero_succAbove,max_assoc] at he ⊢
        convert! he using 1
      _ ≤ _ := by
        rw [integral_prod _ hf]
        apply integral_mono hf.integral_prod_left hm
        intro z
        exact ih ν (fun i => Y i.succ) (fun i => hi i.succ) (fun j => v (j+1)) (fun j => hv (j+1))
          (fun i => hstep i.succ) (fun i => hmono i.succ) (max a (Y 0 z))
          (((hmono 0).trans ha).trans (le_max_left _ _))
private lemma phi_bound (ε : ℝ) (x w : ℝ≥0∞) : phi ε x w ≤ x+w := by
  have he := Real.exp_pos ε
  have h (a : ℝ) (ha : a ≤ 1 + Real.exp ε) :
      ENNReal.ofReal (a/(1+Real.exp ε)) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by linarith : 0 < 1 + Real.exp ε)).2 ha)
  calc
    phi ε x w ≤ 1 * max x w + 1 * min x w :=
      add_le_add (mul_le_mul_left (h (Real.exp ε) (by linarith)) _) (mul_le_mul_left (h 1 (by linarith)) _)
    _ = x+w := by rcases le_total x w with h|h <;> simp [h, add_comm]


private lemma finite_seq {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) (hF : InClass F) (j : ℕ) :
    Wseq ε F j ≠ ∞ := by
  by_cases hj : j < n
  · let i : Fin n := ⟨j,hj⟩
    let w := Wseq ε F (j+1)
    have hw := finite_seq ε F hF (j+1)
    haveI : IsProbabilityMeasure (F i) := (hF i).1
    have hb : (∫⁻ x, phi ε x w ∂F i) ≤ mean (F i) + w := by
      calc
        _ ≤ ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)+w ∂F i := lintegral_mono fun x => phi_bound ε x w
        _ = _ := by simp [lintegral_add_left measurable_coe_nnreal_ennreal, mean]
    rw [Wseq,dif_pos hj]
    exact (max_lt (max_lt (hF i).2.lt_top hw.lt_top) (hb.trans_lt (ENNReal.add_lt_top.mpr ⟨(hF i).2.lt_top,hw.lt_top⟩))).ne
  · simp [Wseq,hj]
termination_by n-j


private lemma le_peak {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : y i ≤ peak y := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact le_max_left _ _
    | succ j => exact (ih (fun i => y i.succ) j).trans (le_max_right _ _)

theorem solution (ε : ℝ) (he : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F) :
    Lε ε F ≤ ENNReal.ofReal (2*(Real.exp ε/(1+Real.exp ε)))*W ε F := by
  let p := Real.exp ε/(1+Real.exp ε)
  have hE := Real.one_le_exp_iff.mpr he
  have he0 := Real.exp_pos ε
  have hp : 1/2 ≤ p := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp0 : 0 ≤ 2*p := by linarith
  let v (j : ℕ) := (Wseq ε F j).toReal
  have hv (j : ℕ) : 0 ≤ v j := ENNReal.toReal_nonneg
  have hcast (j : ℕ) : ENNReal.ofReal (v j) = Wseq ε F j := ENNReal.ofReal_toReal (finite_seq ε F hF j)
  have hstep (i : Fin n) : v i.val = val p (F i) (v (i.val+1)) := by
    let w : ℝ≥0 := ⟨v (i.val+1),hv _⟩
    have hc : (w : ℝ≥0∞) = Wseq ε F (i.val+1) := by rw [← hcast (i.val+1)]; congr 1; exact Subtype.ext (by simp [w,Real.toNNReal_of_nonneg (hv _)])
    have h := val_real ε (F i) (hF i) w
    rw [hc] at h
    have hpos : 0 ≤ val p (F i) (v (i.val+1)) := (hv _).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [← ENNReal.toReal_ofReal hpos]
    apply congrArg ENNReal.toReal
    rw [Wseq, dif_pos i.isLt]
    exact h.symm
  rw [(theorem_4_4 ε he F hF).2.2.2]
  unfold Lε
  refine iSup_le fun Ω => iSup_le fun m => iSup_le fun Q => iSup_le fun hQ => ?_
  haveI (i : Fin n) : IsProbabilityMeasure (F i) := (hF i).1
  haveI (i : Fin n) : IsMarkovKernel (Q i) := (hQ i).1
  let μ := fun i => F i ⊗ₘ Q i
  let Y := fun i => posteriorMean (F i) (Q i)
  have hi (i : Fin n) : Integrable (Y i) (μ i) := integrable_condExp
  have hprof := peak_prop μ Y hi p v hv (fun i a ha => by
    rw [hstep i] at ha ⊢
    exact val_step _ (F i) (hF i) _ (hi i) p _ _ hp hp1 (hv _) ha
      (posterior_option ε he _ (hF i) _ (hQ i))) (fun i => by rw [hstep i]; exact (le_max_right _ _).trans (le_max_left _ _))
    (v 0) le_rfl
  have hprof' : profile p (v 0) (v 0) = 2*p*v 0 := by
    unfold profile
    rw [max_eq_right (by nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (hv 0)] : v 0 ≤ p*(v 0+v 0))]
    ring
  rw [hprof'] at hprof
  let f := fun z : Fin n → ℝ≥0 × Ω => max (v 0) (peak (fun i => Y i (z i)))
  have hf : Integrable f (Measure.pi μ) := (integrable_const _).sup (peak_int _ (fun i =>
    (measurePreserving_eval μ i).integrable_comp_of_integrable (hi i)))
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂Measure.pi μ := by
      apply lintegral_mono
      intro z
      exact iSup_le fun i => ENNReal.ofReal_le_ofReal ((le_peak (fun j => Y j (z j)) i).trans (le_max_right (v 0) _))
    _ = ENNReal.ofReal (∫ z, f z ∂Measure.pi μ) := (ofReal_integral_eq_lintegral_ofReal hf
      (ae_of_all _ fun z => (hv 0).trans (le_max_left _ _))).symm
    _ ≤ _ := by
      have := ENNReal.ofReal_le_ofReal hprof
      rw [ENNReal.ofReal_mul hp0,hcast] at this
      exact this
