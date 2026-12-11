-- Prove2me | solution 1 for Mata2024.Bridges.barrierSmoothedGridCashCorrectionLimitFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:37.888076+00:00
-- url     : https://prove2.me/submissions/59c283ce-38b3-4613-a6b4-4df160948f5e

import Theorems.hex_c2.hex_9a.Thm_Noba2021_Bridges_cashCellChordSeparation
import Theorems.hex_d4.hex_0b.Thm_Noba2021_Bridges_stieltjesDividendChordLimitAE
import Theorems.hex_c2.hex_00.Thm_Noba2021_Bridges_stieltjesInjectionChordLimitAE
import Theorems.hex_ce.hex_d2.Thm_Mata2024_Bridges_expectedControlledMeshCashSeparatesFromUnitMoment
import Theorems.hex_40.hex_ce.Thm_Noba2021_Bridges_stieltjesUniformCashCellRepresentation
import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 1≤β) (π : Policy Ω) (hπ : Admissible M q x π)
    (b a : ℝ) (hab : a<b) (T : ℝ≥0) (hT : 0<T)
    (w d : ℝ → ℝ) (hw : Slopes w β) (hLip : LipschitzWith ⟨β,zero_le_one.trans hβ⟩ w)
    (hd : Continuous d) (hWD : ∀ t, HasDerivAt w (d t) t)
    (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (Y : Ω×ℝ → ℝ) (A B : Ω → StieltjesFunction ℝ)
    (hPath : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
      (A ω).measure=pathMeasure (fun t => π.L t ω) ∧
      (B ω).measure=pathMeasure (fun t => π.R t ω) ∧
      (A ω).measure ⟂ₘ (B ω).measure ∧
      (∀ᵐ s ∂(A ω).measure,Y (ω,s)=b) ∧
      (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
      ∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) :
    let j (ω : Ω) (s : ℝ) := B ω s-Function.leftLim (B ω) s
    let K (ω : Ω) (s : ℝ) :=
      Real.exp (-q*s)*((if j ω s=0 then d 0 else (w 0-w (-j ω s))/j ω s)-β)
    let δ (n : ℕ) := T/((n:ℝ≥0)+1)
    let t (n i : ℕ) := (i:ℝ≥0)*δ n
    let y (n i : ℕ) (ω : Ω) := reserve M x π (t n (i+1)) ω
    let l (n i : ℕ) (ω : Ω) := π.L (t n (i+1)) ω-π.L (t n i) ω
    let r (n i : ℕ) (ω : Ω) := π.R (t n (i+1)) ω-π.R (t n i) ω
    AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure) P ∧
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), Real.exp (-q*(t n (i+1):ℝ)) *
      ∫ ω,w (y n i ω)-w (y n i ω+l n i ω-r n i ω)+l n i ω-β*r n i ω ∂P)
      atTop (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure ∂P)) := by
  dsimp only
  let δ (n : ℕ) := T/((n:ℝ≥0)+1)
  let t (n i : ℕ) := (i:ℝ≥0)*δ n
  let k (n : ℕ) (s : ℝ) := ⌈s/(δ n:ℝ)⌉₊ - 1
  let e (n i : ℕ) := Real.exp (-q*(t n (i+1):ℝ))
  let l (n i : ℕ) (ω : Ω) := π.L (t n (i+1)) ω-π.L (t n i) ω
  let r (n i : ℕ) (ω : Ω) := π.R (t n (i+1)) ω-π.R (t n i) ω
  let y (n i : ℕ) (ω : Ω) := reserve M x π (t n (i+1)) ω
  let CL (n : ℕ) (ω : Ω) (s : ℝ) :=
    let i := k n s
    e n i*(1-(w (y n i ω+l n i ω-r n i ω)-w (y n i ω-r n i ω))/l n i ω)
  let CR (n : ℕ) (ω : Ω) (s : ℝ) :=
    let i := k n s
    e n i*((w (y n i ω)-w (y n i ω-r n i ω))/r n i ω-β)
  let J (ω : Ω) (s : ℝ) := B ω s-Function.leftLim (B ω) s
  let K (ω : Ω) (s : ℝ) :=
    Real.exp (-q*s)*((if J ω s=0 then d 0 else (w 0-w (-J ω s))/J ω s)-β)
  let mL (ω : Ω) := (A ω).measure.restrict (Ioc (0:ℝ) (T:ℝ))
  let mR (ω : Ω) := (B ω).measure.restrict (Ioc (0:ℝ) (T:ℝ))
  let Φ (n : ℕ) (ω : Ω) := (∫ s,CL n ω s ∂mL ω)+(∫ s,CR n ω s ∂mR ω)
  let Φ₀ (ω : Ω) := ∫ s,K ω s ∂mR ω
  have hδ (n : ℕ) : (δ n:ℝ)=(T:ℝ)/((n:ℝ)+1) := by simp [δ]
  have hT' : (0:ℝ)<(T:ℝ) := NNReal.coe_pos.mpr hT
  have hK (n : ℕ) : Measurable (k n) :=
    (measurable_of_countable (f:=fun i : ℕ => i-1)).comp
      ((measurable_id.div_const (δ n:ℝ)).nat_ceil)
  have hcL (n : ℕ) (ω : Ω) : Measurable (CL n ω) :=
    (measurable_of_countable (f:=fun i : ℕ =>
      e n i*(1-(w (y n i ω+l n i ω-r n i ω)-w (y n i ω-r n i ω))/l n i ω))).comp (hK n)
  have hcR (n : ℕ) (ω : Ω) : Measurable (CR n ω) :=
    (measurable_of_countable (f:=fun i : ℕ =>
      e n i*((w (y n i ω)-w (y n i ω-r n i ω))/r n i ω-β))).comp (hK n)
  have hP (n : ℕ) : AEStronglyMeasurable (Φ n) P := by
    -- Replace each path integral by the explicit finite sum in its actual cash increments.
    let fL (i : ℕ) (ω : Ω) := e n i*(1-(w (y n i ω+l n i ω-r n i ω)-w (y n i ω-r n i ω))/l n i ω)
    let fR (i : ℕ) (ω : Ω) := e n i*((w (y n i ω)-w (y n i ω-r n i ω))/r n i ω-β)
    have hLE (t : ℝ≥0) : Measurable (π.L t) := (hπ.1.1 t).mono (F.le t) le_rfl
    have hRE (t : ℝ≥0) : Measurable (π.R t) := (hπ.1.2.1 t).mono (F.le t) le_rfl
    have hl (i : ℕ) : Measurable (l n i) := (hLE _).sub (hLE _)
    have hr (i : ℕ) : Measurable (r n i) := (hRE _).sub (hRE _)
    have hy (i : ℕ) : Measurable (y n i) := by
      let u := t n (i+1)
      have hXm : Measurable (M.X u) := (M.adapted u).mono (F.le u) le_rfl
      exact (((measurable_const (a:=x)).add hXm).sub (hLE u)).add (hRE u)
    have hw' : Measurable w := hLip.continuous.measurable
    have hFL (i : ℕ) : Measurable (fL i) := by
      have hA := hw'.comp (((hy i).add (hl i)).sub (hr i))
      have hB := hw'.comp ((hy i).sub (hr i))
      have hC := (hA.sub hB).div (hl i)
      exact (measurable_const (a:=e n i)).mul ((measurable_const (a:=(1:ℝ))).sub hC)
    have hFR (i : ℕ) : Measurable (fR i) :=
      measurable_const.mul ((((hw'.comp (hy i)).sub (hw'.comp ((hy i).sub (hr i)))).div (hr i)).sub measurable_const)
    have HH : Measurable (fun ω =>
      (∑ i ∈ Finset.range (n+1), fL i ω*l n i ω)+(∑ i ∈ Finset.range (n+1), fR i ω*r n i ω)) :=
      (Finset.measurable_sum _ (fun i _ => (hFL i).mul (hl i))).add
        (Finset.measurable_sum _ (fun i _ => (hFR i).mul (hr i)))
    refine HH.aestronglyMeasurable.congr ?_
    filter_upwards [hPath,hπ.1.2.2] with ω ho hp
    have H := (Noba2021.Bridges.stieltjesUniformCashCellRepresentation (fun u => π.L u ω)
      hp.1 hp.2.2.1 hp.2.2.2.2.1 T hT n (fun i => fL i ω)).2
    have H' := (Noba2021.Bridges.stieltjesUniformCashCellRepresentation (fun u => π.R u ω)
      hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2 T hT n (fun i => fR i ω)).2
    rw [← H,← H']
    unfold Φ mL mR
    rw [ho.2.1,ho.2.2.1]
  have hBounds (ω : Ω) (hLm : Monotone (fun u => π.L u ω))
      (hRm : Monotone (fun u => π.R u ω)) (n : ℕ) (s : ℝ) :
      ‖CL n ω s‖≤2*β ∧ ‖CR n ω s‖≤2*β := by
    let i := k n s
    have ht : t n i ≤ t n (i+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (δ n).coe_nonneg
    have hL : 0 ≤ l n i ω := sub_nonneg.mpr (hLm ht)
    have hR : 0 ≤ r n i ω := sub_nonneg.mpr (hRm ht)
    have H := Noba2021.Bridges.cashCellChordSeparation w β hβ hw
      (y n i ω) (l n i ω) (r n i ω) hL hR
    have hE : 0 ≤ e n i ∧ e n i≤1 := ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (t n (i+1)).coe_nonneg)⟩
    constructor
    · change ‖e n i*(1-(w (y n i ω+l n i ω-r n i ω)-w (y n i ω-r n i ω))/l n i ω)‖≤2*β
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hE.1]
      apply (mul_le_of_le_one_left (abs_nonneg _) hE.2).trans
      rcases hL.eq_or_lt with h|h
      · simp only [← h,div_zero,sub_zero,abs_one]
        linarith
      · exact (H.2.1 h).trans (by linarith)
    · change ‖e n i*((w (y n i ω)-w (y n i ω-r n i ω))/r n i ω-β)‖≤2*β
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hE.1]
      apply (mul_le_of_le_one_left (abs_nonneg _) hE.2).trans
      rcases hR.eq_or_lt with h|h
      · simp only [← h,div_zero,zero_sub,abs_neg,abs_of_nonneg (zero_le_one.trans hβ)]
        linarith
      · exact H.2.2 h
  -- Pointwise Stieltjes convergence and the expectation step are handled below.
  have hPoint : ∀ᵐ ω ∂P, Tendsto (fun n => Φ n ω) atTop (𝓝 (Φ₀ ω)) := by
    filter_upwards [hPath,hπ.1.2.2] with ω ho hp
    haveI : IsFiniteMeasure (mL ω) := ⟨by simp [mL,StieltjesFunction.measure_Ioc]⟩
    haveI : IsFiniteMeasure (mR ω) := ⟨by simp [mR,StieltjesFunction.measure_Ioc]⟩
    have HL := Noba2021.Bridges.stieltjesDividendChordLimitAE (A ω) (B ω) (fun s => Y (ω,s)) w a b q (T:ℝ)
      hT' hab hAff ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2.2
    have HR := Noba2021.Bridges.stieltjesInjectionChordLimitAE (B ω) (fun s => Y (ω,s)) w d q β (T:ℝ)
      hT' hd hWD ho.2.2.2.2.2.1 ho.2.2.2.2.2.2
    have ht' (n i : ℕ) : (t n i:ℝ) = (i:ℝ)*((T:ℝ)/((n:ℝ)+1)) := by
      simp only [t,NNReal.coe_mul,NNReal.coe_natCast,hδ]
    have hL' (n i : ℕ) : A ω ((i:ℝ)*((T:ℝ)/((n:ℝ)+1))) = π.L (t n i) ω := by
      rw [← ht']
      exact (ho.1 _).1
    have hR' (n i : ℕ) : B ω ((i:ℝ)*((T:ℝ)/((n:ℝ)+1))) = π.R (t n i) ω := by
      rw [← ht']
      exact (ho.1 _).2.1
    have hY' (n i : ℕ) : Y (ω,(i:ℝ)*((T:ℝ)/((n:ℝ)+1))) = reserve M x π (t n i) ω := by
      rw [← ht']
      exact (ho.1 _).2.2
    have hNext (n i : ℕ) :
        ((i:ℝ)+1)*((T:ℝ)/((n:ℝ)+1)) = (t n (i+1):ℝ) := by
      rw [ht',Nat.cast_succ]
    have hLN (n i : ℕ) : A ω (((i:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))) = π.L (t n (i+1)) ω := by
      have hh := hL' n (i+1)
      simpa only [Nat.cast_add,Nat.cast_one] using hh
    have hRN (n i : ℕ) : B ω (((i:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))) = π.R (t n (i+1)) ω := by
      have hh := hR' n (i+1)
      simpa only [Nat.cast_add,Nat.cast_one] using hh
    have hYN (n i : ℕ) : Y (ω,((i:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))) = reserve M x π (t n (i+1)) ω := by
      have hh := hY' n (i+1)
      simpa only [Nat.cast_add,Nat.cast_one] using hh
    have HL' : ∀ᵐ s ∂mL ω,Tendsto (fun n => CL n ω s) atTop (𝓝 0) := by
      filter_upwards [HL] with s h
      simpa only [hNext,← ht',fun t => (ho.1 t).1,fun t => (ho.1 t).2.1,fun t => (ho.1 t).2.2,
        CL,e,k,l,r,y,hδ] using h
    have HR' : ∀ᵐ s ∂mR ω,Tendsto (fun n => CR n ω s) atTop (𝓝 (K ω s)) := by
      filter_upwards [HR] with s h
      simpa only [hNext,← ht',fun t => (ho.1 t).2.1,fun t => (ho.1 t).2.2,
        CR,K,J,e,k,r,y,hδ] using h
    -- Dominating range estimates for the actual finite cells use their nonnegative increments.
    have hBL (n : ℕ) : ∀ᵐ s ∂mL ω, ‖CL n ω s‖≤2*β :=
      Eventually.of_forall (fun s => (hBounds ω hp.1 hp.2.1 n s).1)
    have hBR (n : ℕ) : ∀ᵐ s ∂mR ω, ‖CR n ω s‖≤2*β :=
      Eventually.of_forall (fun s => (hBounds ω hp.1 hp.2.1 n s).2)
    have HL'' := tendsto_integral_of_dominated_convergence (fun _ : ℝ => 2*β)
      (fun n => (hcL n ω).aestronglyMeasurable) (integrable_const _) hBL HL'
    have HR'' := tendsto_integral_of_dominated_convergence (fun _ : ℝ => 2*β)
      (fun n => (hcR n ω).aestronglyMeasurable) (integrable_const _) hBR HR'
    simpa only [Φ,Φ₀,integral_zero,zero_add] using HL''.add HR''
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hP hPoint,?_⟩
  have hI := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment M hM q x hq π hπ T
  have hDom (n : ℕ) : ∀ᵐ ω ∂P, ‖Φ n ω‖≤(2*β)*(π.L T ω+π.R T ω) := by
    filter_upwards [hPath,hπ.1.2.2] with ω ho hp
    haveI : IsFiniteMeasure (mL ω) := ⟨by simp [mL,StieltjesFunction.measure_Ioc]⟩
    haveI : IsFiniteMeasure (mR ω) := ⟨by simp [mR,StieltjesFunction.measure_Ioc]⟩
    have hBL := norm_integral_le_of_norm_le (integrable_const (μ:=mL ω) (2*β))
      (Eventually.of_forall (fun s => (hBounds ω hp.1 hp.2.1 n s).1))
    have hBR := norm_integral_le_of_norm_le (integrable_const (μ:=mR ω) (2*β))
      (Eventually.of_forall (fun s => (hBounds ω hp.1 hp.2.1 n s).2))
    have hML : (mL ω univ).toReal≤π.L T ω := by
      dsimp only [mL]
      rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ((A ω).mono T.coe_nonneg)),
        ← NNReal.coe_zero, (ho.1 T).1,(ho.1 0).1]
      linarith [hp.2.2.1]
    have hMR : (mR ω univ).toReal≤π.R T ω := by
      dsimp only [mR]
      rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ((B ω).mono T.coe_nonneg)),
        ← NNReal.coe_zero,(ho.1 T).2.1,(ho.1 0).2.1]
      linarith [hp.2.2.2.1]
    rw [integral_const,smul_eq_mul,measureReal_def,mul_comm] at hBL hBR
    calc
      _ ≤ ‖∫ s,CL n ω s ∂mL ω‖+‖∫ s,CR n ω s ∂mR ω‖ := norm_add_le ..
      _ ≤ (2*β)*π.L T ω+(2*β)*π.R T ω := add_le_add
        (hBL.trans (mul_le_mul_of_nonneg_left hML (by positivity)))
        (hBR.trans (mul_le_mul_of_nonneg_left hMR (by positivity)))
      _ = _ := by ring
  have H := tendsto_integral_of_dominated_convergence (fun ω => (2*β)*(π.L T ω+π.R T ω))
    hP ((hI.1.add hI.2.1).const_mul _) hDom hPoint
  have hSum (n : ℕ) := Mata2024.Bridges.expectedControlledMeshCashSeparatesFromUnitMoment M hM q x β hq hβ π hπ
    w hw ⟨β,zero_le_one.trans hβ⟩ hLip T hT n
  have hΦ (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), e n i*(∫ ω,w (y n i ω)-
        w (y n i ω+l n i ω-r n i ω)+l n i ω-β*r n i ω ∂P))=∫ ω,Φ n ω ∂P := by
    refine (hSum n).trans ?_
    apply integral_congr_ae
    filter_upwards [hPath] with ω ho
    unfold Φ mL mR
    rw [ho.2.1,ho.2.2.1]
  simpa only [Φ₀,mR,K,J,← hΦ] using H
