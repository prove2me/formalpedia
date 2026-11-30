-- Prove2me | solution 1 for Kyprianou.Ch06.meshSignedProbabilityLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:49:11.517728+00:00
-- url     : https://prove2.me/submissions/60125b67-7eba-4ae7-b237-57f19b1da65a

import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Mathlib.MeasureTheory.Function.Floor
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_be.hex_65.Thm_Kyprianou_Ch06_levyUniformMeshIIDIncrements
import Theorems.hex_2b.hex_72.Thm_Kyprianou_Ch06_discreteGeometricSignPersistence
import Mathlib.Probability.Distributions.Geometric
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false


/-- Adjoin a fresh independent geometric clock without changing the walk law. -/
private theorem localProduct {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (p : Real) (hp : 0<p ∧ p<1) :
    let Q := P.prod (geometricMeasure (⟨p,hp.1.le,hp.2.le⟩ : unitInterval))
    IsProbabilityMeasure Q ∧
      Q.map Prod.fst=P ∧
      (∀ n : Nat, Measurable (fun z : Omega × Nat => S n z.1)) ∧
      (∀ᵐ z ∂Q, S 0 z.1=0) ∧
      (∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1 ∈ A i} =
          ∏ i : Fin k, Q {z | S 1 z.1 ∈ A i}) ∧
      (∀ n : Nat, Q {z | z.2=n}=ENNReal.ofReal (p*(1-p)^n)) ∧
      (∀ (n k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | z.2=n ∧ ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} =
          Q {z | z.2=n} * Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i}) := by
  let u : unitInterval := ⟨p,hp.1.le,hp.2.le⟩
  have hu : u≠0 := fun h => (ne_of_gt hp.1) (congrArg Subtype.val h)
  let g := geometricMeasure u
  let Q := P.prod g
  have hmap : Q.map Prod.fst=P := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply measurable_fst hA]
    have he : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Nat) := by ext z; simp
    rw [he,Measure.prod_prod,measure_univ,mul_one]
  have hl (A : Set Omega) (hA : MeasurableSet A) :
      Q (Prod.fst ⁻¹' A)=P A := by rw [← Measure.map_apply measurable_fst hA,hmap]
  refine ⟨inferInstance,hmap,fun n => (hS n).comp measurable_fst,?_,?_,?_,?_⟩
  · exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (hS 0) measurable_const)).mp (by rwa [hmap])
  · intro k A hA
    let C : Set Omega := {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i}
    have hC : MeasurableSet C := by
      rw [show C=⋂ i : Fin k, (fun w => S (i.val+1) w-S i.val w) ⁻¹' A i by ext w; simp [C]]
      exact MeasurableSet.iInter fun i => ((hS _).sub (hS _)) (hA i)
    change Q (Prod.fst ⁻¹' C)=_
    rw [hl C hC]
    rw [show P C=∏ i : Fin k, P {w | S 1 w∈A i} from hRect k A hA]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hl _ (hS 1 (hA i))).symm
  · intro n
    rw [show {z : Omega × Nat | z.2=n} = univ ×ˢ {n} by ext z; simp,
      Measure.prod_prod,measure_univ,one_mul,geometricMeasure_singleton hu]
    congr 1
    exact mul_comm _ _
  · intro n k A hA
    let C : Set Omega := {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i}
    have hC : MeasurableSet C := by
      rw [show C=⋂ i : Fin k, (fun w => S (i.val+1) w-S i.val w) ⁻¹' A i by ext w; simp [C]]
      exact MeasurableSet.iInter fun i => ((hS _).sub (hS _)) (hA i)
    rw [show {z : Omega × Nat | z.2=n ∧ ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} = C ×ˢ {n} by ext z; simp [C,and_comm],
      show {z : Omega × Nat | z.2=n} = univ ×ˢ {n} by ext z; simp,
      show {z : Omega × Nat | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} = C ×ˢ univ by ext z; simp [C],
      Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,one_mul,mul_one,mul_comm]

/-- Compare geometric-horizon persistence with persistence before a
fixed deterministic time. The ceiling cutoff controls the clock mass. -/
private theorem localBounds {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (B : Set Real) (hB : MeasurableSet B) (h d : NNReal) (hh : 0<h) (hd : 0<d) :
    let q := Real.exp (-(h:Real))
    let p := 1-q
    let g := geometricMeasure (⟨p,by dsimp [p,q]; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.coe_nonneg)),by dsimp [p,q]; linarith [Real.exp_pos (-(h:Real))]⟩ : unitInterval)
    let Q := P.prod g
    let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
    let C : Set (Omega × Nat) := {z | ∀ j : Nat, 0<j → j≤z.2 → X ((j:NNReal)*h) z.1∉B}
    P A * ENNReal.ofReal (1-Real.exp (-(d:Real))) ≤ Q C ∧
      Q C ≤ P A + ENNReal.ofReal (1-Real.exp (-(d:Real)-(h:Real))) := by
  dsimp only
  let q := Real.exp (-(h:Real))
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast hh))
  let p := 1-q
  let u : unitInterval := ⟨p,sub_nonneg.mpr hq1.le,by dsimp [p]; linarith⟩
  let g := geometricMeasure u
  let Q := P.prod g
  let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
  let C : Set (Omega × Nat) := {z | ∀ j : Nat, 0<j → j≤z.2 → X ((j:NNReal)*h) z.1∉B}
  let n := Nat.ceil ((d:Real)/(h:Real))
  have hnlo : (d:Real)≤(n:Real)*(h:Real) := (div_le_iff₀ (by exact_mod_cast hh)).mp (Nat.le_ceil _)
  have hnhi : (n:Real)*(h:Real)<(d:Real)+(h:Real) := by
    calc
      _ < ((d:Real)/(h:Real)+1)*(h:Real) := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg d.coe_nonneg h.coe_nonneg)) (by exact_mod_cast hh)
      _ = _ := by rw [add_mul,div_mul_cancel₀ _ (by exact_mod_cast ne_of_gt hh),one_mul]
  have hA : MeasurableSet A := by
    rw [show A = ⋂ j : Nat, {w | 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B} by ext w; simp [A]]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : 0<j ∧ (j:NNReal)*h<d
    · have he : {w | 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B} = (X ((j:NNReal)*h) ⁻¹' B)ᶜ := by ext w; simp [hj.1,hj.2]
      rw [he]
      exact (hX ((j:NNReal)*h) hB).compl
    · rcases not_and_or.mp hj with h|h <;> simp [h]
  have hu : u≠0 := fun he => (ne_of_gt (sub_pos.mpr hq1)) (congrArg Subtype.val he)
  have hz : Measurable (fun k : Nat => (k:WithTop Nat)) := measurable_of_countable _
  have hg := geometricCountSurvivalWithInfinity g (fun k : Nat => (k:WithTop Nat)) hz q ⟨hq0,hq1.le⟩
    (fun k => by
      rw [show {w : Nat | (w:WithTop Nat)=(k:WithTop Nat)}={k} by ext w; simp]
      rw [geometricMeasure_singleton hu]
      congr 1
      change (1-(1-q))^k*(1-q)=(1-q)*q^k
      rw [sub_sub_cancel]
      ring) n
  have htail : g (Ici n)=ENNReal.ofReal (q^n) := by
    simpa [Ici,WithTop.coe_le_coe] using hg
  have hlow : g (Iio n)=ENNReal.ofReal (1-q^n) := by
    rw [← Set.compl_Ici,measure_compl measurableSet_Ici (measure_ne_top _ _),htail,measure_univ,
      ← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (pow_nonneg hq0.le _)]
  have hleft : A ×ˢ Iio n ⊆ C := by
    rintro ⟨w,k⟩ ⟨hw,hk⟩ j hj hjk
    have hjn : j<n := lt_of_le_of_lt hjk hk
    have hj' : (j:Real) < (d:Real)/(h:Real) := by
      have hceil : j < Nat.ceil ((d:Real)/(h:Real)) := hjn
      exact Nat.lt_ceil.mp hceil
    exact hw j hj (by exact_mod_cast (lt_div_iff₀ (by exact_mod_cast hh)).mp hj')
  have hright : C ⊆ (A ×ˢ univ) ∪ (univ ×ˢ Iio n) := by
    rintro ⟨w,k⟩ hw
    by_cases hk : k<n
    · exact Or.inr ⟨mem_univ _,hk⟩
    · apply Or.inl
      refine ⟨?_,mem_univ _⟩
      intro j hj hjd
      have hjn : j<n := Nat.lt_ceil.mpr ((lt_div_iff₀ (by exact_mod_cast hh)).mpr (by exact_mod_cast hjd))
      exact hw j hj (hjn.le.trans (le_of_not_gt hk))
  have hlow' : P A*g (Iio n) ≤ Q C := by
    rw [← Measure.prod_prod]
    exact measure_mono hleft
  have hup' : Q C≤P A+g (Iio n) := by
    refine (measure_mono hright).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
  have he : q^n=Real.exp (-(n:Real)*(h:Real)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hlow,he] at hlow' hup'
  change _ ≤ Q C ∧ Q C≤_
  refine ⟨?_,?_⟩
  · refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) (P A)).trans hlow'
    linarith [Real.exp_le_exp.mpr (show -(n:Real)*(h:Real)≤-(d:Real) by linarith)]
  · refine hup'.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) (P A))
    linarith [Real.exp_le_exp.mpr (show -(d:Real)-(h:Real)≤-(n:Real)*(h:Real) by linarith)]
/-- For both choices of upward entrance set, the geometrically sampled
walk supplies the signed probability series and the deterministic time bounds
on one common product probability space. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (B : Set Real) (hB : B=Ioi 0 ∨ B=Ici 0) :
    ∃ T : NNReal → ENNReal,
      (∀ h, T h≤1) ∧
      (∀ h : NNReal, 0<h →
        (T h).toReal =
          Real.exp (-(∑' n : Nat, (Real.exp (-(h:Real)))^(n+1)/(n+1:Real)*
            (P {w | X (((n+1:Nat):NNReal)*h) w∈B}).toReal))) ∧
      (∀ h d : NNReal, 0<h → 0<d →
        let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
        P A * ENNReal.ofReal (1-Real.exp (-(d:Real))) ≤ T h ∧
        T h ≤ P A + ENNReal.ofReal (1-Real.exp (-(d:Real)-(h:Real)))) := by
  let p (h : NNReal) := 1-Real.exp (-(h:Real))
  have hp0 (h : NNReal) : 0≤p h := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.coe_nonneg))
  have hp1 (h : NNReal) : p h≤1 := by dsimp [p]; linarith [Real.exp_pos (-(h:Real))]
  let g (h : NNReal) := geometricMeasure (⟨p h,hp0 h,hp1 h⟩ : unitInterval)
  let Q (h : NNReal) := P.prod (g h)
  let T (h : NNReal) : ENNReal :=
    if 0<h then Q h {z | ∀ j : Nat, 0<j → j≤z.2 → X ((j:NNReal)*h) z.1∉B} else 0
  have hm (h : NNReal) (hh : 0<h) : IsProbabilityMeasure (Q h) ∧
      (Q h).map Prod.fst=P ∧
      (∀ n : Nat, Measurable (fun z : Omega × Nat => X ((n:NNReal)*h) z.1)) ∧
      (∀ᵐ z ∂Q h, X (0*h) z.1=0) ∧
      (∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q h {z | ∀ i : Fin k, X (((i.val+1:Nat):NNReal)*h) z.1-X ((i.val:NNReal)*h) z.1 ∈ A i} =
          ∏ i : Fin k, Q h {z | X (1*h) z.1 ∈ A i}) ∧
      (∀ n : Nat, Q h {z | z.2=n}=ENNReal.ofReal (p h*(1-p h)^n)) ∧
      (∀ (n k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q h {z | z.2=n ∧ ∀ i : Fin k, X (((i.val+1:Nat):NNReal)*h) z.1-X ((i.val:NNReal)*h) z.1 ∈ A i} =
          Q h {z | z.2=n} * Q h {z | ∀ i : Fin k, X (((i.val+1:Nat):NNReal)*h) z.1-X ((i.val:NNReal)*h) z.1 ∈ A i}) := by
    let S (n : Nat) := X ((n:NNReal)*h)
    obtain ⟨hS,h0,hRect⟩ := levyUniformMeshIIDIncrements P X hX h hh
    have hp : 0<p h ∧ p h<1 := ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast hh))),by dsimp [p]; linarith [Real.exp_pos (-(h:Real))]⟩
    simpa only [S,Q,g,Nat.cast_zero,Nat.cast_one] using localProduct P S hS h0 hRect (p h) hp
  refine ⟨T,?_,?_,?_⟩
  · intro h
    by_cases hh : 0<h
    · letI : IsProbabilityMeasure (Q h) := (hm h hh).1
      simp only [T,if_pos hh]
      exact prob_le_one
    · simp [T,hh]
  · intro h hh
    obtain ⟨hProb,hmap,hS,h0,hRect,hGeo,hInd⟩ := hm h hh
    letI : IsProbabilityMeasure (Q h) := hProb
    have hp : 0<p h ∧ p h<1 := ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast hh))),by dsimp [p]; linarith [Real.exp_pos (-(h:Real))]⟩
    let S (n : Nat) (z : Omega × Nat) := X ((n:NNReal)*h) z.1
    have hsign := discreteGeometricSignPersistence (Q h) S Prod.snd (p h) hp hS measurable_snd
      (by simpa only [S,Nat.cast_zero] using h0) (by simpa only [S,Nat.cast_one] using hRect) hGeo hInd
    have hLift (n : Nat) (A : Set Real) (hA : MeasurableSet A) :
        Q h {z | S n z∈A} = P {w | X ((n:NNReal)*h) w∈A} := by
      rw [← hmap]
      change Q h (Prod.fst ⁻¹' (X ((n:NNReal)*h) ⁻¹' A)) =
        ((Q h).map Prod.fst) (X ((n:NNReal)*h) ⁻¹' A)
      rw [Measure.map_apply measurable_fst (hX.1 _ hA)]
    have he : 1-p h=Real.exp (-(h:Real)) := by dsimp [p]; ring
    rcases hB with rfl|rfl
    · simp only [T,if_pos hh,mem_Ioi,not_lt]
      convert hsign.1 using 2
      simp only [he]
      congr 1
      apply tsum_congr
      intro n
      rw [show Q h {z | 0<S (n+1) z}=P {w | 0<X (((n+1:Nat):NNReal)*h) w} from hLift _ (Ioi 0) measurableSet_Ioi]
    · simp only [T,if_pos hh,mem_Ici,not_le]
      convert hsign.2 using 2
      simp only [he]
      congr 1
      apply tsum_congr
      intro n
      rw [show Q h {z | 0≤S (n+1) z}=P {w | 0≤X (((n+1:Nat):NNReal)*h) w} from hLift _ (Ici 0) measurableSet_Ici]
  · intro h d hh hd
    have hBm : MeasurableSet B := hB.elim (fun h => h ▸ measurableSet_Ioi) (fun h => h ▸ measurableSet_Ici)
    simpa only [T,if_pos hh,Q,g,p] using localBounds P X hX.1 B hBm h d hh hd