-- Prove2me | solution 1 for InfoGen.HighProb.monitor_info_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:37:26.524678+00:00
-- url     : https://prove2.me/submissions/ef63dce7-559d-4b2e-9c63-5c77764f2691

import Mathlib
import Definitions.hex_61.hex_ee.Def_InfoGen_HighProb_Setting

open MeasureTheory ProbabilityTheory InformationTheory LearnStability.Characterization
open scoped ENNReal NNReal
open InfoGen.HighProb
noncomputable section
open scoped ProbabilityTheory
open InfoGen.Expected
namespace ParallelInfo
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma pair (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R S : Measure Y) [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    klDiv (P.prod R) (Q.prod S) ≤ klDiv P Q + klDiv R S := by
  have a := klDiv_compProd_eq_add P Q (Kernel.const X R) (Kernel.const X S)
  have b := klDiv_compProd_left R S (Kernel.const Y P)
  simp only [Measure.compProd_const] at a b
  rw [a]
  apply add_le_add le_rfl
  simpa only [Measure.prod_swap,b] using klDiv_map_le (R.prod P) (S.prod P) measurable_swap

def copies (P : Measure X) (m : ℕ) := Measure.pi (fun _ : Fin m => P)

instance (P : Measure X) [IsProbabilityMeasure P] (m : ℕ) :
    IsProbabilityMeasure (copies P m) := by unfold copies;infer_instance

lemma tensor (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m : ℕ) :
    klDiv (copies P m) (copies Q m) ≤ m * klDiv P Q := by
  induction m with
  | zero =>
    have h : copies P 0 = copies Q 0 := by
      unfold copies
      apply Measure.pi_eq
      intro s _
      rw [Measure.pi_pi];simp
    rw [h,klDiv_eq_zero_iff.mpr rfl]
    exact bot_le
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0
    have h (R : Measure X) [IsProbabilityMeasure R] :
        (R.prod (copies R m)).map e.symm = copies R (m+1) :=
      (MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => R) 0)).map_eq
    rw [← h P,← h Q]
    refine (klDiv_map_le _ _ e.symm.measurable).trans ((pair _ _ _ _).trans ?_)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ih le_rfl

def join (m : ℕ) (p : (Fin m → X) × (Fin m → Y)) := fun i => (p.1 i,p.2 i)
def splitRows (m : ℕ) (p : Fin m → X × Y) := ((fun i => (p i).1),fun i => (p i).2)

lemma unpair (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m : ℕ) :
    (copies (P.prod Q) m).map (splitRows m) = (copies P m).prod (copies Q m) := by
  have jm : Measurable (join (X:=X) (Y:=Y) m) := by unfold join; fun_prop
  have sm : Measurable (splitRows (X:=X) (Y:=Y) m) := by unfold splitRows;fun_prop
  have eq : copies (P.prod Q) m = ((copies P m).prod (copies Q m)).map (join m) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply jm (MeasurableSet.univ_pi hs), Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage jm)]
    let F := fun i x => Q (Prod.mk x ⁻¹' s i)
    have fm (i) : Measurable (F i) := measurable_measure_prodMk_left (hs i)
    have eq (x : Fin m → X) : copies Q m (Prod.mk x ⁻¹' (join m ⁻¹' Set.univ.pi s)) =
        ∏ i, F i (x i) := by
      rw [show Prod.mk x ⁻¹' (join m ⁻¹' Set.univ.pi s) = Set.univ.pi (fun i => Prod.mk (x i) ⁻¹' s i) by
        ext y; simp [Set.mem_pi,join],copies,Measure.pi_pi]
    simp_rw [eq]
    rw [copies,lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : Fin m → X) => F i (x i))
      (iIndepFun_pi (μ:=fun _ : Fin m => P) (X:=F) (fun i => (fm i).aemeasurable))
      (fun i => (fm i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [Measure.prod_apply (hs i)]
    have pr := measurePreserving_eval (fun _ : Fin m => P) i
    exact (lintegral_map (fm i) pr.measurable).symm.trans (by rw [pr.map_eq])
  rw [eq,Measure.map_map sm jm]
  exact Measure.map_id

lemma applyCopies (P : Measure X) [IsProbabilityMeasure P] (f : X → Y)
    (hf : Measurable f) (m : ℕ) :
    (copies P m).map (fun x i => f (x i)) = copies (P.map f) m := by
  have : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  exact Measure.pi_map_pi (μ:=fun _ : Fin m => P) (f:=fun _ => f) (fun _ => hf.aemeasurable)

lemma splitKL (R : Measure (X × Y)) [IsProbabilityMeasure R] (m : ℕ) :
    mutualInfo ((copies R m).map (splitRows m)) ≤ m * mutualInfo R := by
  have sm : Measurable (splitRows (X:=X) (Y:=Y) m) := by unfold splitRows;fun_prop
  have fst : ((copies R m).map (splitRows m)).fst = copies R.fst m := by
    rw [Measure.fst,Measure.map_map measurable_fst sm]
    exact applyCopies R Prod.fst measurable_fst m
  have snd : ((copies R m).map (splitRows m)).snd = copies R.snd m := by
    rw [Measure.snd,Measure.map_map measurable_snd sm]
    exact applyCopies R Prod.snd measurable_snd m
  unfold mutualInfo
  rw [fst,snd,← unpair]
  exact (klDiv_map_le _ _ sm).trans (tensor _ _ m)

end ParallelInfo
open ParallelInfo

open scoped ProbabilityTheory
namespace RiskLaw
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
def obs (ℓ : W → Z → ℝ) (p : (Fin n → Z) × W) := (empRiskVec ℓ p.1,p.2)
lemma om (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (obs (n:=n) ℓ) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun w => ?_) measurable_snd
  change Measurable (fun p : (Fin n → Z) × W => (∑ j, ℓ w (p.1 j))/n)
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun j _ =>
    hℓ.comp (measurable_const.prodMk ((measurable_pi_apply j).comp measurable_fst))
end RiskLaw
open RiskLaw
open Real
open scoped ProbabilityTheory
namespace Monitor
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]

lemma cheapest (P : Measure (X × Y)) [IsProbabilityMeasure P] (Q : Measure Y)
    [IsProbabilityMeasure Q] :
    mutualInfo P ≤ klDiv P (P.fst.prod Q) := by
  let R := P.fst.prod Q
  let S := P.fst.prod P.snd
  by_cases h : klDiv P R = ⊤
  · exact h.symm ▸ (le_top : mutualInfo P ≤ (⊤:ℝ≥0∞))
  have k : klDiv P.snd Q ≤ klDiv P R := by
    have r := klDiv_map_le P R measurable_snd
    rwa [show R.map Prod.snd = Q from Measure.snd_prod] at r
  have kn := ne_top_of_le_ne_top h k
  obtain ⟨ac,hi⟩ := klDiv_ne_top_iff.mp h
  obtain ⟨asnd,hsnd⟩ := klDiv_ne_top_iff.mp kn
  let d := fun p : X × Y => (P.snd.rnDeriv Q) p.2
  have dm : Measurable d := (Measure.measurable_rnDeriv _ _).comp measurable_snd
  have eq : R.withDensity d = S := by
    unfold R d S
    rw [← prod_withDensity_right (Measure.measurable_rnDeriv _ _),Measure.withDensity_rnDeriv_eq _ _ asnd]
  have pos : ∀ᵐ z ∂P, 0 < d z := ae_of_ae_map measurable_snd.aemeasurable (Measure.rnDeriv_pos asnd)
  have a : P ≪ S := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    rw [← eq,withDensity_apply_eq_zero dm] at hz
    have sub : s ≤ᵐ[P] ({z | d z ≠ 0} ∩ s : Set (X × Y)) := by
      filter_upwards [pos] with z hz
      exact fun h => ⟨hz.ne',h⟩
    exact le_antisymm ((measure_mono_ae sub).trans (ac hz).le) bot_le
  have re : S.rnDeriv R =ᵐ[R] d := by rw [← eq];exact Measure.rnDeriv_withDensity _ dm
  have id : llr P S =ᵐ[P] fun z => llr P R z - llr P.snd Q z.2 := by
    filter_upwards [ac.ae_le (Measure.rnDeriv_mul_rnDeriv (κ:=R) a),
      ac.ae_le re,Measure.rnDeriv_pos a,a.ae_le (Measure.rnDeriv_lt_top P S),pos,
      ac.ae_le (Measure.rnDeriv_lt_top S R)] with z he hr h₁ h₂ h₃ h₄
    change P.rnDeriv S z * S.rnDeriv R z = P.rnDeriv R z at he
    rw [hr] at he h₄
    change log (P.rnDeriv S z).toReal = log (P.rnDeriv R z).toReal - log (d z).toReal
    rw [← he, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h₁.ne' h₂.ne).ne'
      (ENNReal.toReal_pos h₃.ne' h₄.ne).ne', add_sub_cancel_right]
  have ii : Integrable (fun z : X × Y => llr P.snd Q z.2) P :=
    (integrable_map_measure hsnd.1 measurable_snd.aemeasurable).mp hsnd
  have fin := klDiv_ne_top a ((hi.sub ii).congr id.symm)
  change klDiv P S ≤ klDiv P R
  rw [← ENNReal.toReal_le_toReal fin h,toReal_klDiv_of_measure_eq a (by simp),
    toReal_klDiv_of_measure_eq ac (by simp),integral_congr_ae id,integral_sub hi ii]
  have e : (∫ z : X × Y, llr P.snd Q z.2 ∂P) = (klDiv P.snd Q).toReal := by
    rw [toReal_klDiv_of_measure_eq asnd (by simp)]
    exact (integral_map measurable_snd.aemeasurable hsnd.1).symm
  rw [e]
  exact sub_le_self _ ENNReal.toReal_nonneg

lemma densityBound (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (b : ℝ≥0) (hb : 1 ≤ b) (h : P ≤ b • Q) :
    klDiv P Q ≤ ENNReal.ofReal (log b) := by
  let R := b • Q
  have a : P ≪ R := Measure.absolutelyContinuous_of_le h
  have aq : P ≪ Q := by
    intro s hs
    exact a (by simp [R,Measure.smul_apply,hs])
  have le : ∀ᵐ z ∂ R, (P.rnDeriv R z).toReal ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le h] with z hz
    simpa using ENNReal.toReal_mono (b:=1) ENNReal.one_ne_top hz
  have ir : Integrable (llr P R) P := by
    apply (integrable_rnDeriv_mul_log_iff a).mp
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [le] with z hz
    have hp := ENNReal.toReal_nonneg (a:=P.rnDeriv R z)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Real.self_sub_one_le_mul_log hp],
      (mul_nonpos_of_nonneg_of_nonpos hp (Real.log_nonpos hp hz)).trans zero_le_one⟩
  have e := llr_smul_nnreal_right aq b (one_pos.trans_le hb).ne'
  have iq : Integrable (llr P Q) P := by
    apply (ir.add (integrable_const (log (b:ℝ)))).congr
    filter_upwards [e] with z hz
    exact (congrArg (fun t => t + log (b:ℝ)) hz).trans (sub_add_cancel _ _)
  have hl : 0 ≤ log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hb)
  rw [← ENNReal.toReal_le_toReal (klDiv_ne_top aq iq) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hl,toReal_klDiv_of_measure_eq aq (by simp)]
  refine (integral_mono_ae iq (integrable_const (log (b:ℝ))) ?_).trans_eq (by simp)
  filter_upwards [e,a.ae_le le] with z hz hle
  exact sub_nonpos.mp (hz.ge.trans (Real.log_nonpos ENNReal.toReal_nonneg hle))
variable [Fintype I] [Nonempty I] [StandardBorelSpace I]

lemma finiteCost (P : Measure (X × I)) [IsProbabilityMeasure P] (Q : Measure X)
    [IsProbabilityMeasure Q] :
    ∃ U : Measure I, IsProbabilityMeasure U ∧
      klDiv P (Q.prod U) ≤ klDiv P.fst Q + ENNReal.ofReal (log (Fintype.card I)) := by
  let b : ℝ≥0 := Fintype.card I
  have hb : 1 ≤ b := by unfold b;exact_mod_cast Fintype.card_pos (α:=I)
  have bn := (one_pos.trans_le hb).ne'
  let U : Measure I := b⁻¹ • Measure.count
  have hu : b • U = Measure.count := by
    unfold U
    rw [smul_smul,mul_inv_cancel₀ bn,one_smul]
  have up : IsProbabilityMeasure U := by
    constructor
    unfold U b
    rw [Measure.smul_apply,show (Set.univ : Set I) = ↑(Finset.univ : Finset I) by simp,
      Measure.count_apply_finset, Finset.card_univ]
    simp [ENNReal.smul_def, Fintype.card_ne_zero]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  refine ⟨U,up,?_⟩
  have a := klDiv_compProd_eq_add P.fst Q P.condKernel (Kernel.const X U)
  rw [Measure.disintegrate,Measure.compProd_const,Measure.compProd_const] at a
  rw [a]
  apply add_le_add le_rfl
  have h : P ≤ b • (P.fst.prod U) := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.smul_apply,Measure.prod_apply hs,ENNReal.smul_def,smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    conv_lhs => rw [← Measure.disintegrate P P.condKernel,Measure.compProd_apply hs]
    apply lintegral_mono
    intro x
    change P.condKernel x (Prod.mk x ⁻¹' s) ≤ (b : ℝ≥0∞) * U (Prod.mk x ⁻¹' s)
    rw [← smul_eq_mul,← ENNReal.smul_def,← Measure.smul_apply,hu]
    by_cases he : (Prod.mk x ⁻¹' s).Nonempty
    · obtain ⟨i,hi⟩ := he
      exact (prob_le_one).trans ((Measure.count_singleton i).ge.trans
        (measure_mono (Set.singleton_subset_iff.mpr hi)))
    · simp [Set.not_nonempty_iff_eq_empty.mp he]
  simpa [b] using densityBound P (P.fst.prod U) b hb h

lemma select {Z : Type*} [MeasurableSpace Z] (P : Measure ((X × Y) × I)) [IsProbabilityMeasure P]
    (g : Y × I → Z) (hg : Measurable g) :
    mutualInfo (P.map (fun p => (p.1.1,g (p.1.2,p.2)))) ≤
      mutualInfo P.fst + ENNReal.ofReal (log (Fintype.card I)) := by
  let A := P.fst.fst
  let B := P.fst.snd
  obtain ⟨U,up,hu⟩ := finiteCost P (A.prod B)
  let f := fun p : (X × Y) × I => (p.1.1,g (p.1.2,p.2))
  have fm : Measurable f := by unfold f;fun_prop
  have rp : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map fm.aemeasurable
  have bp : IsProbabilityMeasure ((B.prod U).map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have first : (P.map f).fst = A := by
    unfold A f
    rw [Measure.fst_map_prodMk (by fun_prop),Measure.fst,Measure.fst,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  have eq : ((A.prod B).prod U).map f = A.prod ((B.prod U).map g) := by
    let a : ((X × Y) × I) ≃ᵐ (X × Y × I) := MeasurableEquiv.prodAssoc
    change Measure.map ((Prod.map id g) ∘ a) _ = _
    rw [← Measure.map_map (by fun_prop) a.measurable,show ((A.prod B).prod U).map a = _ from Measure.prodAssoc_prod,
      ← Measure.map_prod_map A (B.prod U) measurable_id hg,Measure.map_id]
  refine (cheapest (P.map f) ((B.prod U).map g)).trans ?_
  rw [first,← eq]
  exact (klDiv_map_le _ _ fm).trans hu
end Monitor

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) (hℓ0 : ∀ w z, 0 ≤ ℓ w z)
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (m : ℕ) (hm : 0 < m)
    (ν : Kernel (Fin m → (Fin n → Z) × W) (Fin m × Bool)) [IsMarkovKernel ν]
    (hν : ∀ᵐ q ∂(parallelLaw μ κ m ⊗ₘ ν), ∀ t : Fin m, ∀ r : Bool,
      sgn r * (risk ℓ μ (q.1 t).2 - empRisk ℓ (q.1 t).1 (q.1 t).2) ≤
        sgn q.2.2 * (risk ℓ μ (q.1 q.2.1).2 - empRisk ℓ (q.1 q.2.1).1 (q.1 q.2.1).2))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : lambdaInfo ℓ μ κ ≤ ENNReal.ofReal ε) :
    InfoGen.Expected.mutualInfo ((parallelLaw μ κ m ⊗ₘ ν).map
        (fun q => ((fun t => empRiskVec ℓ (q.1 t).1), ((q.1 q.2.1).2, q.2.1, q.2.2)))) ≤
      ENNReal.ofReal (m * ε + Real.log (2 * m)) := by
  let P := sampleLaw μ n
  have pp : IsProbabilityMeasure P := by unfold P sampleLaw;infer_instance
  let J := P ⊗ₘ κ
  have jp : IsProbabilityMeasure J := by unfold J;infer_instance
  let f := obs (n:=n) ℓ
  have fm : Measurable f := om ℓ hℓ
  have rp : IsProbabilityMeasure (J.map f) := Measure.isProbabilityMeasure_map fm.aemeasurable
  have sm : Measurable (splitRows (X:=W → ℝ) (Y:=W) m) := by unfold splitRows;fun_prop
  have r := splitKL (J.map f) m
  rw [← applyCopies J f fm,Measure.map_map sm (by fun_prop)] at r
  have mn : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let L := parallelLaw μ κ m
  have lp : IsProbabilityMeasure L := by change IsProbabilityMeasure (copies J m);infer_instance
  let F := fun p : Fin m → (Fin n → Z) × W => splitRows m (fun i => f (p i))
  have FM : Measurable F := sm.comp (measurable_pi_lambda _ fun i => fm.comp (measurable_pi_apply i))
  let T := (L ⊗ₘ ν).map (Prod.map F (id : Fin m × Bool → Fin m × Bool))
  have tm := FM.prodMap (measurable_id (α:=Fin m × Bool))
  have tp : IsProbabilityMeasure T := Measure.isProbabilityMeasure_map tm.aemeasurable
  have ft : T.fst = L.map F := by
    unfold T
    rw [Measure.fst, Measure.map_map measurable_fst tm]
    change (L ⊗ₘ ν).map (F ∘ Prod.fst) = _
    rw [← Measure.map_map FM measurable_fst]
    change (L ⊗ₘ ν).fst.map F = _
    rw [Measure.fst_compProd]
  let g := fun p : (Fin m → W) × (Fin m × Bool) => (p.1 p.2.1,p.2)
  have gm : Measurable g := by
    apply measurable_from_prod_countable_left
    intro i
    exact (measurable_pi_apply i.1).prodMk measurable_const
  have h := Monitor.select T g gm
  rw [ft] at h
  unfold T at h
  rw [Measure.map_map (by fun_prop) tm] at h
  refine h.trans ?_
  have hlog : 0 ≤ Real.log (2*m) := Real.log_nonneg (by
    have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  rw [ENNReal.ofReal_add (by positivity) hlog,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,mul_comm (m:ℝ) 2]
  apply add_le_add _ le_rfl
  refine r.trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_left hε bot_le

end
