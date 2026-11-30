-- Prove2me | solution 1 for Kyprianou.Ch06.conditionalSuccessfulLadderMarkTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:36:51.355567+00:00
-- url     : https://prove2.me/submissions/2115fb8a-6835-41bb-a1f9-9b6b481fc2f0

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- The conditional successful ladder mark has the geometrically discounted
defective ladder transform, normalised by the success probability. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat) (N : Omega → WithTop Nat)
    (q : Real) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hS : ∀ n, Measurable (S n)) (hG : Measurable Gamma) (hN : Measurable N)
    (hAtom : ∀ (k : Nat) (A : Set (Nat × Real)), MeasurableSet A →
      P {w | k≤Gamma w ∧ N w=(k:WithTop Nat) ∧ (k,S k w)∈A} =
        ENNReal.ofReal (q^k)*P {w | N w=(k:WithTop Nat) ∧ (k,S k w)∈A})
    (r : ENNReal) (hr : 0<r) (hr1 : r<1)
    (hMass : P {w | N w≠⊤ ∧ (N w).untopD 0≤Gamma w} = 1-r) :
    ∃ mu : Measure (Nat × Real), IsProbabilityMeasure mu ∧
      (∀ A : Set (Nat × Real), MeasurableSet A →
        mu A=P {w | N w≠⊤ ∧ (N w).untopD 0≤Gamma w ∧
          ((N w).untopD 0,S ((N w).untopD 0) w)∈A}/(1-r)) ∧
      (∀ s theta : Real, 0<s → s≤1 →
        (↑(1-r).toReal : Complex)*(∫ z, (s:Complex)^z.1*
          Complex.exp (Complex.I*(↑(theta*z.2):Complex)) ∂mu) =
        ∫ w, if N w=⊤ then 0 else
          (↑((q*s)^(N w).untopD 0):Complex)*
          Complex.exp (Complex.I*(↑(theta*S ((N w).untopD 0) w):Complex)) ∂P) := by
  let T (w : Omega) := (N w).untopD 0
  have hT : Measurable T := (measurable_of_countable _).comp hN
  let Y (w : Omega) := (T w,S (T w) w)
  have hEval : Measurable (fun w => S (T w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hS).comp
      (hT.prodMk measurable_id)
  have hY : Measurable Y := hT.prodMk hEval
  let B : Set Omega := {w | N w≠⊤ ∧ T w≤Gamma w}
  have hB : MeasurableSet B :=
    (hN (measurableSet_singleton ⊤)).compl.inter (measurableSet_le hT hG)
  have hbt : P B=1-r := hMass
  have hpos : 0<1-r := tsub_pos_of_lt hr1
  have hfin : 1-r≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  let mu := (1-r)⁻¹ • (P.restrict B).map Y
  have hmu : IsProbabilityMeasure mu := by
    constructor
    change ((1-r)⁻¹ • (P.restrict B).map Y) univ=1
    rw [Measure.smul_apply,Measure.map_apply hY MeasurableSet.univ,Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,hbt,smul_eq_mul,
      ENNReal.inv_mul_cancel (ne_of_gt hpos) hfin]
  refine ⟨mu,hmu,?_,?_⟩
  · intro A hA
    change ((1-r)⁻¹ • (P.restrict B).map Y) A = _
    rw [Measure.smul_apply,Measure.map_apply hY hA,Measure.restrict_apply (hY hA),smul_eq_mul,div_eq_mul_inv,mul_comm]
    have he : Y ⁻¹' A ∩ B = {w | N w≠⊤ ∧ T w≤Gamma w ∧ (T w,S (T w) w)∈A} := by
      ext w
      simp [B,Y,T,and_assoc,and_comm,and_left_comm]
    rw [he]
  · intro s theta hs hs1
    let f (z : Nat × Real) := (s:Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2):Complex))
    have hf : Measurable f :=
      ((measurable_of_countable (fun n : Nat => (s:Complex)^n)).comp measurable_fst).mul (by fun_prop)
    have hb (z : Nat × Real) : ‖f z‖≤1 := by
      have he : ‖Complex.exp (Complex.I*(↑(theta*z.2):Complex))‖=1 := by
        simp [Complex.norm_exp,Complex.mul_re]
      dsimp [f]
      rw [norm_mul,he,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
      exact pow_le_one₀ hs.le hs1
    have hScale : (↑(1-r).toReal:Complex)*(∫ z, f z ∂mu) =
        ∫ w in B, f (Y w) ∂P := by
      dsimp only [mu]
      rw [integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
        integral_map hY.aemeasurable hf.aestronglyMeasurable,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt (ENNReal.toReal_pos (ne_of_gt hpos) hfin)),
        Complex.ofReal_one,one_mul]
    let A (k : Nat) : Set Omega := {w | N w=(k:WithTop Nat)}
    have hA (k : Nat) : MeasurableSet (A k) := hN (measurableSet_singleton _)
    have hd : Pairwise (Disjoint on A) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun w hi hj =>
        hij (WithTop.coe_inj.mp ((show N w=(i:WithTop Nat) from hi).symm.trans hj))
    have hcover : (⋃ k, A k) = {w | N w≠⊤} := by
      ext w
      constructor
      · intro hw
        obtain ⟨k,hk⟩ := mem_iUnion.mp hw
        exact (show N w=(k:WithTop Nat) from hk).trans_ne WithTop.coe_ne_top
      · intro hw
        cases h : N w with
        | top => exact (hw h).elim
        | coe k => exact mem_iUnion.mpr ⟨k,h⟩
    have hHit : (⋃ k, B ∩ A k)=B := by
      rw [← inter_iUnion,hcover]
      exact inter_eq_left.mpr fun w hw => hw.1
    have hMap (k : Nat) : (P.restrict (B ∩ A k)).map Y =
        ENNReal.ofReal (q^k) • (P.restrict (A k)).map Y := by
      apply Measure.ext
      intro C hC
      rw [Measure.map_apply hY hC,Measure.restrict_apply (hY hC),Measure.smul_apply,
        Measure.map_apply hY hC,Measure.restrict_apply (hY hC),smul_eq_mul]
      have he₁ : Y ⁻¹' C ∩ (B ∩ A k) =
          {w | k≤Gamma w ∧ N w=(k:WithTop Nat) ∧ (k,S k w)∈C} := by
        ext w
        constructor
        · rintro ⟨hy,hb,ha⟩
          have hn : N w=(k:WithTop Nat) := ha
          have ht : T w=k := by dsimp [T]; rw [hn]; rfl
          exact ⟨by simpa only [ht] using hb.2,hn,by change Y w ∈ C at hy; simpa only [Y,ht] using hy⟩
        · rintro ⟨hg,hn,hy⟩
          have ht : T w=k := by dsimp [T]; rw [hn]; rfl
          exact ⟨by change Y w ∈ C; simpa only [Y,ht] using hy,⟨hn.trans_ne WithTop.coe_ne_top,by simpa only [ht] using hg⟩,hn⟩
      have he₂ : Y ⁻¹' C ∩ A k = {w | N w=(k:WithTop Nat) ∧ (k,S k w)∈C} := by
        ext w
        constructor
        · rintro ⟨hy,hn⟩
          have hn' : N w=(k:WithTop Nat) := hn
          have ht : T w=k := by dsimp [T]; rw [hn']; rfl
          exact ⟨hn,by change Y w ∈ C at hy; simpa only [Y,ht] using hy⟩
        · rintro ⟨hn,hy⟩
          have ht : T w=k := by dsimp [T]; rw [hn]; rfl
          exact ⟨by change Y w ∈ C; simpa only [Y,ht] using hy,hn⟩
      rw [he₁,he₂]
      exact hAtom k C hC
    let g (w : Omega) := (↑(q^T w):Complex)*f (Y w)
    have hg : Measurable g :=
      ((measurable_of_countable (fun n : Nat => (↑(q^n):Complex))).comp hT).mul (hf.comp hY)
    have hi : Integrable (fun w => f (Y w)) P :=
      (integrable_const (1:Real)).mono' (hf.comp hY).aestronglyMeasurable (Eventually.of_forall fun w => hb _)
    have hgi : Integrable g P := (integrable_const (1:Real)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun w => by
        dsimp [g]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq _)]
        exact (mul_le_of_le_one_right (pow_nonneg hq _) (hb _)).trans (pow_le_one₀ hq hq1))
    have hTerm (k : Nat) : (∫ w in B ∩ A k, f (Y w) ∂P) = ∫ w in A k, g w ∂P := by
      rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable,hMap,
        integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hq _),Complex.real_smul,
        integral_map hY.aemeasurable hf.aestronglyMeasurable,← integral_const_mul]
      apply setIntegral_congr_fun (hA k)
      intro w hw
      have hn : N w=(k:WithTop Nat) := hw
      have ht : T w=k := by dsimp [T]; rw [hn]; rfl
      simp only [g,ht]
    have hsum := integral_iUnion (fun k => hB.inter (hA k))
      (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right) hi.integrableOn
    rw [hHit] at hsum
    have hsum' := integral_iUnion hA hd hgi.integrableOn
    rw [hcover] at hsum'
    rw [show (∫ z, (s:Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2):Complex)) ∂mu) =
      ∫ z, f z ∂mu from rfl,hScale,hsum]
    simp_rw [hTerm]
    have hFin : MeasurableSet {w | N w≠⊤} := (hN (measurableSet_singleton ⊤)).compl
    rw [← hsum',← integral_indicator hFin]
    apply integral_congr_ae
    filter_upwards [] with w
    by_cases hw : N w=⊤
    · rw [Set.indicator_of_notMem (show w∉{w | N w≠⊤} from by simp [hw]),if_pos hw]
    · rw [Set.indicator_of_mem (show w∈{w | N w≠⊤} from hw),if_neg hw]
      dsimp [g,f,Y,T]
      push_cast
      rw [mul_pow]
      ring
