-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.compoundPoissonDriverFromRationalSkeletonLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:48:13.890532+00:00
-- url     : https://prove2.me/submissions/1ac8b400-4832-41e5-9f87-fdc8d68a9394

import Theorems.hex_f8.hex_97.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonRationalSkeletonDecoder
import Theorems.hex_74.hex_4a.Thm_levy_foundations_compoundDriverFirstArrivalPos
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_40.hex_b5.Thm_Kyprianou_Ch01_compoundPoissonOfMeasurableSequences
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A joint law of clock and mark coordinates transports the entire driver predicate. -/
theorem cp_driver_transport {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : Nat → Omega → Real) (tau Y : Nat → Lambda → Real)
    (r : NNReal) (F : Measure Real)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q)
    (hm : P.map (fun w => ((fun n => a n w),(fun n => b n w))) =
      Q.map (fun w => ((fun n => tau n w),(fun n => Y n w)))) :
    LevyFoundations.IsCompoundPoissonDriver a b r F P := by
  let G (w : Omega) := ((fun n => a n w),(fun n => b n w))
  let H (w : Lambda) := ((fun n => tau n w),(fun n => Y n w))
  have hG : Measurable G := (measurable_pi_iff.mpr ha).prodMk (measurable_pi_iff.mpr hb)
  have hH : Measurable H :=
    (measurable_pi_iff.mpr hd.measurable_interarrival).prodMk
      (measurable_pi_iff.mpr hd.measurable_mark)
  let L (i : Nat ⊕ Nat) (p : (Nat → Real) × (Nat → Real)) :=
    Sum.elim p.1 p.2 i
  have hL (i : Nat ⊕ Nat) : Measurable (L i) := by
    cases i with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hLG (i : Nat ⊕ Nat) : L i ∘ G = Sum.elim a b i := by cases i <;> rfl
  have hLH (i : Nat ⊕ Nat) : L i ∘ H = Sum.elim tau Y i := by cases i <;> rfl
  have he (i : Nat ⊕ Nat) : P.map (Sum.elim a b i) = Q.map (Sum.elim tau Y i) := by
    rw [← hLG,← hLH]
    rw [← Measure.map_map (hL i) hG, ← Measure.map_map (hL i) hH, hm]
  refine ⟨ha,hb,?_,?_,?_⟩
  · apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S A hA
    have hset : ∀ (i : Nat ⊕ Nat), i ∈ S → MeasurableSet (L i ⁻¹' A i) :=
      fun i hi => hL i (hA i hi)
    have hset' : MeasurableSet (⋂ i ∈ S, L i ⁻¹' A i) :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => hset i hi
    have hEq (E : Set ((Nat → Real) × (Nat → Real))) (hE : MeasurableSet E) :
        P (G ⁻¹' E) = Q (H ⁻¹' E) := by
      rw [← Measure.map_apply hG hE,← Measure.map_apply hH hE,hm]
    have hsingle (i : Nat ⊕ Nat) (hi : i ∈ S) :
        P (Sum.elim a b i ⁻¹' A i) = Q (Sum.elim tau Y i ⁻¹' A i) :=
      by
        rw [← hLG, ← hLH, Set.preimage_comp, Set.preimage_comp]
        exact hEq _ (hset i hi)
    have hleft : (⋂ i ∈ S, Sum.elim a b i ⁻¹' A i) =
        G ⁻¹' (⋂ i ∈ S, L i ⁻¹' A i) := by
      ext w
      simp only [mem_iInter,mem_preimage, ← hLG, Function.comp_apply]
    have hright : (⋂ i ∈ S, Sum.elim tau Y i ⁻¹' A i) =
        H ⁻¹' (⋂ i ∈ S, L i ⁻¹' A i) := by
      ext w
      simp only [mem_iInter,mem_preimage, ← hLH, Function.comp_apply]
    rw [hleft,hEq _ hset',← hright,hd.indep.measure_inter_preimage_eq_mul S hA]
    exact Finset.prod_congr rfl (fun i hi => (hsingle i hi).symm)
  · intro j
    exact ⟨(ha j).aemeasurable,(he (Sum.inl j)).trans (hd.law_interarrival j).map_eq⟩
  · intro j
    exact ⟨(hb j).aemeasurable,(he (Sum.inr j)).trans (hd.law_mark j).map_eq⟩

/-- Recover a driver on the original probability space from equality of rational path laws. -/
theorem solution {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real)
    (hr : 0 < r) (hF : F {0} = 0)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q)
    (hm : P.map (fun w (q : ℚ) => X ((q : Real).toNNReal) w) =
      Q.map (fun w (q : ℚ) => LevyFoundations.compoundPoisson 0 tau Y
        (((q : Real).toNNReal : NNReal) : Real) w)) :
    ∃ a b : Nat → Omega → Real,
      LevyFoundations.IsCompoundPoissonDriver a b r F P ∧
      ∀ᵐ w ∂P, ∀ q : ℚ, X ((q : Real).toNNReal) w =
        LevyFoundations.compoundPoisson 0 a b (((q : Real).toNNReal : NNReal) : Real) w := by
  obtain ⟨R,hR,hdec⟩ := WorkerA.compoundPoissonRationalSkeletonDecoder
  let I (T : Nat → Real) (n : Nat) := match n with
    | 0 => T 0
    | j+1 => T (j+1) - T j
  have hI : Measurable I := by
    refine measurable_pi_iff.mpr fun n => ?_
    cases n with
    | zero => exact measurable_pi_apply 0
    | succ j => exact (measurable_pi_apply (j+1)).sub (measurable_pi_apply j)
  let D (z : ℚ → Real) := (I (R z).1,(R z).2)
  have hD : Measurable D := (hI.comp (measurable_fst.comp hR)).prodMk (measurable_snd.comp hR)
  let K (w : Omega) (q : ℚ) := X ((q : Real).toNNReal) w
  let V (w : Lambda) (q : ℚ) := LevyFoundations.compoundPoisson 0 tau Y
    (((q : Real).toNNReal : NNReal) : Real) w
  let H (w : Lambda) := ((fun n => tau n w),(fun n => Y n w))
  have hK : Measurable K := measurable_pi_iff.mpr fun q => hX _
  have hV : Measurable V := measurable_pi_iff.mpr fun q =>
    (Kyprianou.Ch01.compoundPoissonOfMeasurableSequences tau Y
      hd.measurable_interarrival hd.measurable_mark).comp (measurable_id.prodMk measurable_const)
  have hH : Measurable H := (measurable_pi_iff.mpr hd.measurable_interarrival).prodMk
    (measurable_pi_iff.mpr hd.measurable_mark)
  have hz : ∀ᵐ w ∂Q, ∀ n : Nat, Y n w ≠ 0 := by
    apply ae_all_iff.mpr
    intro n
    rw [ae_iff]
    have h := congrArg (fun m : Measure Real => m {0}) (hd.law_mark n).map_eq
    rw [Measure.map_apply (hd.measurable_mark n) (measurableSet_singleton 0),hF] at h
    simpa only [not_not, Set.preimage, Set.mem_singleton_iff] using h
  have hRec : ∀ᵐ w ∂Q, D (V w) = H w := by
    filter_upwards [levy_foundations_compoundDriverArrivalStrictMono hd hr,
      levy_foundations_compoundDriverArrivalDiverges hd hr,
      levy_foundations_compoundDriverFirstArrivalPos hd hr,hz] with w hs ht h0 hn
    let T : Nat → Real := fun n => LevyFoundations.arrival tau n w
    have hskel : V w = fun q : ℚ => LevyFoundations.piecewisePath 0 0 T (fun n => Y n w)
        (max 0 (q : Real)) := by
      funext q
      simp [V,T,LevyFoundations.compoundPoisson,Real.coe_toNNReal,max_comm]
    have hh := hdec T (fun n => Y n w) hs ht h0 hn
    change (I (R (V w)).1,(R (V w)).2) = H w
    rw [hskel,hh]
    apply Prod.ext
    · funext n
      cases n with
      | zero => simp [I,T,H,LevyFoundations.arrival]
      | succ j => simp [I,T,H,LevyFoundations.arrival,Finset.sum_range_succ]
    · rfl
  have hMap : P.map (D ∘ K) = Q.map H := by
    rw [← Measure.map_map hD hK, hm, Measure.map_map hD hV]
    exact Measure.map_congr hRec
  let a (n : Nat) (w : Omega) := (D (K w)).1 n
  let b (n : Nat) (w : Omega) := (D (K w)).2 n
  have ha (n : Nat) : Measurable (a n) :=
    (measurable_pi_apply n).comp (measurable_fst.comp (hD.comp hK))
  have hb (n : Nat) : Measurable (b n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp (hD.comp hK))
  have hdP := cp_driver_transport P Q a b tau Y r F ha hb hd hMap
  let G (p : (Nat → Real) × (Nat → Real)) (q : ℚ) :=
    LevyFoundations.compoundPoisson 0 (fun n p => p.1 n) (fun n p => p.2 n)
      (((q : Real).toNNReal : NNReal) : Real) p
  have hG : Measurable G := by
    refine measurable_pi_iff.mpr fun q => ?_
    exact (Kyprianou.Ch01.compoundPoissonOfMeasurableSequences
      (fun n (p : (Nat → Real) × (Nat → Real)) => p.1 n)
      (fun n (p : (Nat → Real) × (Nat → Real)) => p.2 n)
      (fun n => (measurable_pi_apply n).comp measurable_fst)
      (fun n => (measurable_pi_apply n).comp measurable_snd)).comp
        (measurable_id.prodMk measurable_const)
  have hQ : ∀ᵐ w ∂Q, G (D (V w)) = V w := by
    filter_upwards [hRec] with w hw
    rw [hw]
    rfl
  have hset : MeasurableSet {z : ℚ → Real | G (D z) = z} :=
    measurableSet_eq_fun (hG.comp hD) measurable_id
  have hq := (ae_map_iff hV.aemeasurable hset).mpr hQ
  change ∀ᵐ z ∂Q.map V, G (D z) = z at hq
  change P.map K = Q.map V at hm
  rw [← hm] at hq
  have hp := ae_of_ae_map hK.aemeasurable hq
  refine ⟨a,b,hdP,?_⟩
  filter_upwards [hp] with w hw
  intro q
  exact (congrFun hw q).symm
