-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T02:11:05.217125+00:00
-- url     : https://prove2.me/submissions/86f78d85-7cf8-45bd-b18f-0a6c9b6a6c71

import Definitions.hex_78.hex_5a.Def_MetricMinTest_geomMetric
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_91.hex_5b.Def_MetricMinTest_Cna
import Definitions.hex_ed.hex_7e.Def_MetricMinTest_Bna
import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_03.hex_99.Def_MetricMinTest_Supplement_Cstar
import Definitions.hex_0d.hex_81.Def_MetricMinTest_oneStreamTime
import Definitions.hex_d7.hex_50.Def_MetricMinTest_oneStreamStat
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.Floor.Extended
import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Theorems.hex_3f.hex_d9.Thm_MetricMinTest_lemma_A_1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Definitions.hex_82.hex_83.Def_MetricMinTest_corrPsi
import Definitions.hex_e5.hex_1a.Def_MetricMinTest_corrK
import Definitions.hex_00.hex_25.Def_MetricMinTest_geomProfile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Theorems.hex_3e.hex_8d.Thm_MetricMinTest_proposition_4_1
import Theorems.hex_56.hex_f5.Thm_MetricMinTest_theorem_4_5
import Theorems.hex_69.hex_c4.Thm_MetricMinTest_theorem_3_1
import Theorems.hex_43.hex_17.Thm_MetricMinTest_Supplement_theorem_D
import Theorems.hex_bf.hex_68.Thm_MetricMinTest_theorem_4_9
import Mathlib.Data.ENNReal.Real

section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
abbrev Tape (ι : Type) := ι → ℕ → ℝ
attribute [local instance] Classical.propDecidable
private def CertHit (η a β : ℝ) (x : ℕ → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ β ≤ oneStreamStat η a x k

private theorem cert_time_from_first (η a β : ℝ) (x : ℕ → ℝ) (h : ∃ k, CertHit η a β x k) :
    oneStreamTime η a β x = (Nat.find h : ℕ∞) := by
  classical
  unfold oneStreamTime
  exact le_antisymm ((iInf_le _ (Nat.find h)).trans (iInf_le _ (Nat.find_spec h)))
    (le_iInf fun k => le_iInf fun hk => by exact_mod_cast Nat.find_min' h hk)

private theorem cert_time_top (η a β : ℝ) (x : ℕ → ℝ) (h : ¬∃ k, CertHit η a β x k) :
    oneStreamTime η a β x = ⊤ := by
  unfold oneStreamTime
  exact top_le_iff.mp (le_iInf fun k => le_iInf fun hk => (h ⟨k,hk⟩).elim)

private theorem cert_time_le_iff (η a β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oneStreamTime η a β x ≤ n ↔ ∃ k ≤ n, CertHit η a β x k := by
  classical
  by_cases H : ∃ k, CertHit η a β x k
  · rw [cert_time_from_first η a β x H]
    constructor
    · intro h
      exact ⟨Nat.find H,by exact_mod_cast h,Nat.find_spec H⟩
    · rintro ⟨k,hk,h⟩
      exact_mod_cast (Nat.find_min' H h).trans hk
  · rw [cert_time_top η a β x H]
    constructor
    · intro K
      exact ((not_le_of_gt (show (n : ℕ∞) < ⊤ by simp)) K).elim
    · rintro ⟨k,_,hk⟩
      exact (H ⟨k,hk⟩).elim


theorem cert_oneStreamTime_measurable (η a β : ℝ) :
    Measurable (fun xs : ℕ → ℝ => (oneStreamTime η a β xs : ℝ≥0∞)) := by
  classical
  simp only [oneStreamTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  have he : (fun xs : ℕ → ℝ => ⨅ (_ : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun xs : ℕ → ℝ => if 1 ≤ n ∧ β ≤ oneStreamStat η a xs n then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext xs
    by_cases h : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  have hh : Measurable (fun xs => oneStreamStat η a xs n) := by
    unfold oneStreamStat
    fun_prop
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const hh)

theorem certRow_law {ι : Type} (P : Instance ι) (j : ι) :
    ((Measure.dirac ()).prod (streamLaw P)).map (fun p : Unit × Tape ι => p.2 j) =
      Measure.infinitePi (fun _ : ℕ => P.law j) := by
  change ((Measure.dirac ()).prod (streamLaw P)).map
    ((fun ω : Tape ι => ω j) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod]
  rw [show (Measure.dirac () : Measure Unit) Set.univ = 1 from measure_univ,one_smul]
  exact Measure.infinitePi_map_eval (fun i : ι =>
    Measure.infinitePi (fun _ : ℕ => P.law i)) j

theorem phase_cert_depends_prefix_recovered (η a β : ℝ) (N : ℕ) (x y : ℕ → ℝ)
    (h : ∀ t < N, x t = y t) :
    (oneStreamTime η a β x ≤ (N:ℕ∞)) ↔ oneStreamTime η a β y ≤ (N:ℕ∞) := by
  have E (k : ℕ) (hk : k ≤ N) : oneStreamStat η a x k = oneStreamStat η a y k := by
    unfold oneStreamStat
    congr 2
    apply Finset.sum_congr rfl
    intro t ht
    rw [h t ((Finset.mem_range.mp ht).trans_le hk)]
  rw [cert_time_le_iff,cert_time_le_iff]
  constructor
  · rintro ⟨k,hk,h1,h2⟩
    exact ⟨k,hk,h1,(E k hk) ▸ h2⟩
  · rintro ⟨k,hk,h1,h2⟩
    exact ⟨k,hk,h1,(E k hk).symm ▸ h2⟩

noncomputable def phase_round_recovered {ι : Type} [Fintype ι] (S : Finset ι)
    (η a β : ℝ) (N : ℕ) : RoundTester ι 1 := by
  classical
  exact { Ξ := Unit
          μξ := Measure.dirac ()
          counts := fun _ _ _ i => if i ∈ S then N else 0
          accept := fun _ ω => decide (∀ i ∈ S, oneStreamTime η a β (ω i) ≤ (N:ℕ∞)) }

theorem phase_round_recovered_spec {ι : Type} [Fintype ι] (S : Finset ι)
    (η a β : ℝ) (N : ℕ) :
    let T := phase_round_recovered S η a β N
    T.IsAdapted ∧ (∀ ξ ω,T.cost ξ ω = S.card * N) ∧
    MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 p.2 = true} := by
  classical
  intro T
  have C (ξ : T.Ξ) (ω : Tape ι) (i : ι) :
      T.totalCount ξ ω i = if i ∈ S then N else 0 := by
    simp [T,phase_round_recovered,RoundTester.totalCount]
  have A (ξ : T.Ξ) (ω : Tape ι) :
      T.accept ξ ω = true ↔ ∀ i ∈ S, oneStreamTime η a β (ω i) ≤ (N:ℕ∞) :=
    by change decide (∀ i ∈ S, oneStreamTime η a β (ω i) ≤ (N:ℕ∞)) = true ↔ _; simp
  refine ⟨⟨fun _ _ _ _ _ => rfl,?_⟩,?_,?_⟩
  · intro ξ ω ω' H
    apply Bool.eq_iff_iff.mpr
    rw [A,A]
    refine forall_congr' (fun i => ?_)
    apply imp_congr_right
    intro hi
    apply phase_cert_depends_prefix_recovered
    intro t ht
    apply H i t
    rw [C,if_pos hi]
    exact ht
  · intro ξ ω
    unfold RoundTester.cost
    simp_rw [C]
    rw [← Finset.sum_filter]
    simp
  · have E : {p : T.Ξ × Tape ι | T.accept p.1 p.2 = true} =
        ⋂ i ∈ S, {p : T.Ξ × Tape ι | oneStreamTime η a β (p.2 i) ≤ (N:ℕ∞)} := by
      ext p
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      exact A p.1 p.2
    rw [E]
    refine MeasurableSet.biInter S.countable_toSet (fun i _ => ?_)
    have Mr : Measurable (fun p : T.Ξ × Tape ι => p.2 i) := (measurable_pi_apply i).comp measurable_snd
    have M := (cert_oneStreamTime_measurable η a β).comp Mr
    simpa only [Function.comp_apply, ENat.toENNReal_le] using measurableSet_le M
      (measurable_const (a:=((N:ℕ∞):ENNReal)))

theorem phase_expected_le_hard_recovered {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) : Cna d γ δ ≤ Bna d γ δ := by
  classical
  unfold Bna
  refine le_iInf fun N => le_iInf fun ⟨T,hT,hN⟩ => ?_
  unfold Cna
  refine (iInf_le _ T).trans ((iInf_le _ hT).trans ?_)
  letI : IsProbabilityMeasure T.μξ := hT.1
  calc
    _ ≤ ∫⁻ _ , (N:ENNReal) ∂T.μξ :=
      lintegral_mono (fun ξ => by
        rw [← ENNReal.coe_natCast (T.naCost ξ), ← ENNReal.coe_natCast N, ENNReal.coe_le_coe]
        exact_mod_cast hN ξ)
    _ = _ := by simp




end MetricMinTest.Supplement

end

section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem phase_fixed_budget_recovered {ι : Type} [Fintype ι] (S : Finset ι)
    (d : ι → ι → ℝ) (γ δ η a β ε : ℝ) (N : ℕ)
    (hd0 : 0 ≤ δ) (hd : δ ≤ 1) (hde : (S.card:ENNReal)*ENNReal.ofReal ε ≤ ENNReal.ofReal δ)
    (hbad : ∀ P : Instance ι, InClass d P → IsViolating P → ∃ j ∈ S, P.mean j ≤ a)
    (hgood : ∀ P : Instance ι, IsPositive d γ P → ∀ j ∈ S, a+η ≤ P.mean j)
    (test : ∀ P : Instance ι, ∀ j ∈ S,
      let μ := Measure.infinitePi (fun _ : ℕ => P.law j)
      (P.mean j ≤ a → μ {x | oneStreamTime η a β x ≤ (N:ℕ∞)} ≤ ENNReal.ofReal δ) ∧
      (a+η ≤ P.mean j → μ {x | (N:ℕ∞) < oneStreamTime η a β x} ≤ ENNReal.ofReal ε)) :
    Bna d γ δ ≤ ((S.card*N:ℕ):ENNReal) := by
  classical
  let T := phase_round_recovered S η a β N
  obtain ⟨had,hcost,hA⟩ := phase_round_recovered_spec S η a β N
  have ha (p : T.Ξ × Tape ι) :
      T.accept p.1 p.2 = true ↔ ∀ i ∈ S, oneStreamTime η a β (p.2 i) ≤ (N:ℕ∞) := by
    change decide (∀ i ∈ S, oneStreamTime η a β (p.2 i) ≤ (N:ℕ∞)) = true ↔ _
    simp
  have hprob : IsProbabilityMeasure T.μξ := by
    change IsProbabilityMeasure (Measure.dirac ())
    infer_instance
  have hvalid : T.IsValid d γ δ := by
    refine ⟨hprob,had,hA,?_ ,?_⟩
    · convert (measurable_const (a:=((S.card*N:ℕ):ENNReal))) using 1
      funext p
      rw [hcost]
    · intro P hP
      let μ := T.μξ.prod (streamLaw P)
      let E := {p : T.Ξ × Tape ι | T.accept p.1 p.2 = true}
      let hit (j : ι) := {x : ℕ → ℝ | oneStreamTime η a β x ≤ (N:ℕ∞)}
      let row (j : ι) (p : T.Ξ × Tape ι) := p.2 j
      have hrow (j : ι) : Measurable (row j) := (measurable_pi_apply j).comp measurable_snd
      have hmap (j : ι) : μ.map (row j) = Measure.infinitePi (fun _ : ℕ => P.law j) := certRow_law P j
      have hhit (j : ι) : MeasurableSet (hit j) := by
        simpa only [hit,ENat.toENNReal_le] using measurableSet_le
          (cert_oneStreamTime_measurable η a β) (measurable_const (a:=((N:ℕ∞):ENNReal)))
      have Hset : MeasurableSet E := hA
      letI : IsProbabilityMeasure (streamLaw P) := by
        unfold streamLaw
        infer_instance
      letI : IsProbabilityMeasure μ := by
        haveI := hprob
        dsimp [μ]
        infer_instance
      constructor
      · intro hv
        obtain ⟨j,hj,hjmean⟩ := hbad P hP hv
        change μ E ≤ _
        have hsub : E ⊆ (row j) ⁻¹' hit j := fun p hp => (ha p).1 hp j hj
        calc
          _ ≤ μ ((row j) ⁻¹' hit j) := measure_mono hsub
          _ = _ := by
            rw [← Measure.map_apply (hrow j) (hhit j),hmap]
          _ ≤ _ := (test P j hj).1 hjmean
      · intro hp
        change ENNReal.ofReal (1-δ) ≤ μ E
        have hcomp : Eᶜ = ⋃ j ∈ S, (row j) ⁻¹' (hit j)ᶜ := by
          ext p
          simp only [E,hit,Set.mem_compl_iff,Set.mem_ofPred_eq,ha,Set.mem_iUnion,Set.mem_preimage,row,
            not_forall,Classical.not_imp]
        have hfail : μ Eᶜ ≤ ENNReal.ofReal δ := by
          rw [hcomp]
          refine (measure_biUnion_finset_le _ _).trans ?_
          calc
            _ ≤ ∑ j ∈ S,ENNReal.ofReal ε := Finset.sum_le_sum (fun j hj => by
              rw [← Measure.map_apply (hrow j) (hhit j).compl,hmap]
              simpa only [hit, Set.compl_ofPred, not_le] using (test P j hj).2 (hgood P hp j hj))
            _ = (S.card:ENNReal)*ENNReal.ofReal ε := by simp
            _ ≤ _ := hde
        rw [measure_compl Hset (measure_ne_top _ _), measure_univ] at hfail
        have he : ENNReal.ofReal δ ≤ 1 := by exact ENNReal.ofReal_le_one.mpr hd
        have hE : μ E ≤ 1 := prob_le_one
        have K := tsub_le_tsub_left hfail (1:ENNReal)
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hE] at K
        rwa [ENNReal.ofReal_sub _ hd0, ENNReal.ofReal_one]
  unfold Bna
  exact (iInf_le _ (S.card*N)).trans (iInf_le _ ⟨T,hvalid,fun ξ => (hcost ξ _).le⟩)


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement
theorem lev_le_iff_agree {m b : ℕ} (x y : Fin m → Fin b) (t : ℕ) :
    lev x y ≤ t ↔ ∀ i : Fin m, t ≤ (i:ℕ) → x i = y i := by
  constructor
  · intro H i hi
    by_contra e
    unfold lev at H
    have B : (i:ℕ)+1 ≤ (Finset.univ.filter (fun j => x j ≠ y j)).sup (fun j => (j:ℕ)+1) :=
      Finset.le_sup (f := fun j : Fin m => (j:ℕ)+1) (by simp [e])
    omega
  · intro H
    unfold lev
    apply Finset.sup_le
    intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact Nat.succ_le_iff.mpr (lt_of_not_ge (fun h => e (H i h)))

theorem lev_symm_exact {m b : ℕ} (x y : Fin m → Fin b) : lev x y = lev y x := by
  unfold lev
  congr 1
  ext i
  simp [ne_comm]

theorem lev_self_exact {m b : ℕ} (x : Fin m → Fin b) : lev x x = 0 := by
  simp [lev]

theorem lev_eq_zero_iff {m b : ℕ} {x y : Fin m → Fin b} : lev x y = 0 ↔ x = y := by
  constructor
  · intro H
    funext i
    exact (lev_le_iff_agree x y 0).1 H.le i (Nat.zero_le _)
  · rintro rfl
    exact lev_self_exact _

theorem lev_triangle_exact {m b : ℕ} (x y z : Fin m → Fin b) :
    lev x z ≤ max (lev x y) (lev y z) := by
  apply (lev_le_iff_agree _ _ _).2
  intro i hi
  exact ((lev_le_iff_agree x y _).1 le_rfl i ((le_max_left _ _).trans hi)).trans
    ((lev_le_iff_agree y z _).1 le_rfl i ((le_max_right _ _).trans hi))

theorem lev_le_depth {m b : ℕ} (x y : Fin m → Fin b) : lev x y ≤ m :=
  (lev_le_iff_agree _ _ _).2 fun i hi => (not_le_of_gt i.isLt hi).elim

theorem phase_geom_gap_pos_recovered (b : ℕ) (hb : 2 ≤ b) (α γ : ℝ) (hγ : 0 < γ) (t : ℕ) :
    0 < geomProfile b α γ t := by
  have B : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  exact mul_pos hγ (Real.rpow_pos_of_pos B _)

theorem phase_geom_gap_anti_recovered (b : ℕ) (hb : 2 ≤ b) (α γ : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    Antitone (geomProfile b α γ) := by
  intro s t H
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have st : (s:ℝ) ≤ t := by exact_mod_cast H
  unfold geomProfile
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb'
    (neg_le_neg (mul_le_mul_of_nonneg_left st hα))) hγ

theorem phase_geom_distance_bound_recovered {b m : ℕ} (hb : 2 ≤ b) (α γ : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (x y : Fin m → Fin b) :
    geomMetric b m α γ x y ≤ γ - geomProfile b α γ m := by
  have H := phase_geom_gap_anti_recovered b hb α γ hα hγ (lev_le_depth x y)
  simpa [geomMetric,gapMetric,geomProfile] using sub_le_sub_left H γ

theorem phase_geom_pseudometric_recovered (b m : ℕ) (hb : 2 ≤ b) (α γ : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) : IsPseudometric (geomMetric b m α γ) := by
  let f (t : ℕ) := geomProfile b α γ 0 - geomProfile b α γ t
  have hf : Monotone f := fun _ _ h => sub_le_sub_left (phase_geom_gap_anti_recovered b hb α γ hα hγ h) _
  have f0 : f 0 = 0 := sub_self _
  have fn (t : ℕ) : 0 ≤ f t := f0 ▸ hf (Nat.zero_le t)
  refine ⟨?_,?_,?_⟩
  · intro i
    change f (lev i i) = 0
    rw [lev_self_exact,f0]
  · intro i j
    change f (lev i j) = f (lev j i)
    rw [lev_symm_exact]
  · intro i j k
    change f (lev i k) ≤ f (lev i j) + f (lev j k)
    apply (hf (lev_triangle_exact i j k)).trans
    rw [hf.map_max]
    exact max_le (le_add_of_nonneg_right (fn _)) (le_add_of_nonneg_left (fn _))




end MetricMinTest.Supplement

end

section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem certificate_direct_probability {ι : Type} (P : Instance ι) (j : ι)
    (a η β : ℝ) (ha : 0 ≤ a) (hη : 0 < η) (hβ : 0 < β) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let μ := Measure.infinitePi (fun _ : ℕ => P.law j)
    (P.mean j ≤ a →
      μ {xs | oneStreamTime η a β xs ≤ (N : ℕ∞)} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a+η ≤ P.mean j → max (4*β) (32*Real.log (1/ε)) ≤ (N:ℝ)*η^2 →
      μ {xs | (N : ℕ∞) < oneStreamTime η a β xs} ≤ ENNReal.ofReal ε) ∧
    (a+η ≤ P.mean j →
      (∫⁻ xs, ((min (oneStreamTime η a β xs) (N : ℕ∞) : ℕ∞) : ENNReal) ∂μ) ≤
        ENNReal.ofReal (2*(β+η)/(η^2))) := by
  intro μ
  let X (t : ℕ) (xs : ℕ → ℝ) := xs t
  have hm (t : ℕ) : Measurable (X t) := measurable_pi_apply t
  have H (t : ℕ) : μ.map (X t) = P.law j := Measure.infinitePi_map_eval _ t
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P.law j) (X := fun _ x => x) (fun _ => measurable_id)
  have hX (t : ℕ) : ∀ᵐ xs ∂μ, X t xs ∈ Set.Icc (-1:ℝ) 1 := by
    rw [ae_iff]
    change μ ((X t) ⁻¹' (Set.Icc (-1:ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply (hm t) measurableSet_Icc.compl,H t]
    exact P.support j
  have hmean (t : ℕ) : ∫ xs, X t xs ∂μ = P.mean j := by
    have H' := integral_map (μ := μ) (hm t).aemeasurable
      (f := fun x : ℝ => x) (measurable_id.aestronglyMeasurable)
    rw [H t] at H'
    exact H'.symm
  have hh := lemma_A_1 μ X hm hind hX (P.mean j) hmean a η β ha hη hβ
  exact ⟨fun hn => hh.1 hn N,fun hg hcap => hh.2.1 hg N ε hε hcap,fun hg => hh.2.2.1 hg N⟩

theorem phase_fixed_log_budget_recovered {ι : Type} [Fintype ι] (S : Finset ι) (hS : S.Nonempty)
    (d : ι → ι → ℝ) (γ δ η a : ℝ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/10)) (hη : η ∈ Set.Ioc (0:ℝ) 1) (ha : 0 ≤ a)
    (hbad : ∀ P : Instance ι, InClass d P → IsViolating P → ∃ j ∈ S, P.mean j ≤ a)
    (hgood : ∀ P : Instance ι, IsPositive d γ P → ∀ j ∈ S, a+η ≤ P.mean j) :
    Bna d γ δ ≤ ENNReal.ofReal (33*((η^2)⁻¹*(S.card:ℝ)*Real.log ((S.card:ℝ)/δ))) := by
  let k := (S.card:ℝ)
  let ε := δ/k
  let β := Real.log (1/ε)
  let N := ⌈32*β/η^2⌉₊
  have hk : 1 ≤ k := by
    change (1:ℝ) ≤ S.card
    exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr hS)
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have he : 0 < ε := div_pos hδ.1 hk0
  have heδ : ε ≤ δ := (div_le_iff₀ hk0).mpr (by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hk hδ.1.le))
  have hβ : 1 ≤ β := by
    have H : (10:ℝ) ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith [heδ, hδ.2])
    calc
      (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ Real.log (1/ε) := Real.log_le_log (Real.exp_pos _)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 10)).trans H)
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have Eβ : Real.exp (-β) = ε := by
    change Real.exp (-(Real.log (1/ε))) = ε
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr he)]
    simp [one_div]
  have Elog : β = Real.log (k/δ) := by
    dsimp [β,ε]
    rw [one_div_div]
  have hn : 32*β ≤ (N:ℝ)*η^2 :=
    (div_le_iff₀ (sq_pos_of_pos hη.1)).mp (Nat.le_ceil _)
  have hcap : max (4*β) (32*Real.log (1/ε)) ≤ (N:ℝ)*η^2 :=
    max_le (by linarith only [hn,hβ0]) hn
  have hone : 1 ≤ β/η^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hη.1)).mpr
    nlinarith [hη.1,hη.2,hβ]
  have hN : (N:ℝ) ≤ 33*(β/η^2) := by
    have H := (Nat.ceil_lt_add_one
      (show 0 ≤ 32*β/η^2 by positivity)).le
    change (N:ℝ) ≤ 32*β/η^2+1 at H
    rw [mul_div_assoc] at H
    linarith only [H,hone]
  have hde : (S.card:ENNReal)*ENNReal.ofReal ε ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change k*(δ/k) ≤ δ
    field_simp [hk0.ne']; exact le_rfl
  have HB := phase_fixed_budget_recovered S d γ δ η a β ε N hδ.1.le (by linarith [hδ.2]) hde hbad hgood
    (fun P j _ => by
      have hh := certificate_direct_probability P j a η β ha hη.1 hβ0 N ε he
      exact ⟨fun h => ((hh.1 h).trans (ENNReal.ofReal_le_ofReal (Eβ ▸ heδ))),
        fun h => hh.2.1 h hcap⟩)
  apply HB.trans
  rw [← ENNReal.ofReal_natCast, Nat.cast_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ k*(33*(β/η^2)) := mul_le_mul_of_nonneg_left hN hk0.le
    _ = _ := by rw [← Elog, div_eq_mul_inv]; ring

theorem phase_one_center_upper_recovered (b m : ℕ) (hb : 2 ≤ b) (α γ δ : ℝ)
    (hα : 0 < α) (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/10)) :
    Bna (geomMetric b m α γ) γ δ ≤
      ENNReal.ofReal (33*((γ^2)⁻¹*((b:ℝ)^m)^(2*α)*Real.log (1/δ))) := by
  classical
  let i : Fin m → Fin b := fun _ => ⟨0,by omega⟩
  let η := geomProfile b α γ m
  have hη : 0 < η := phase_geom_gap_pos_recovered b hb α γ hγ.1 m
  have hηg : η ≤ γ := by
    have H := phase_geom_gap_anti_recovered b hb α γ hα.le hγ.1.le (Nat.zero_le m)
    simpa [η,geomProfile] using H
  have E := phase_fixed_log_budget_recovered ({i}:Finset (Fin m → Fin b)) ⟨i,by simp⟩
    (geomMetric b m α γ) γ δ η (γ-η) hδ ⟨hη,by linarith [hγ.2]⟩
    (sub_nonneg.mpr hηg) (by
      intro P hP hn
      obtain ⟨j,hj⟩ := hn
      refine ⟨i,by simp,?_⟩
      have H := (le_abs_self (P.mean i-P.mean j)).trans ((hP i j).trans
        (phase_geom_distance_bound_recovered hb α γ hα.le hγ.1.le i j))
      linarith only [H,hj]) (by
      intro P hP j _
      have H := hP.2 j
      linarith only [H])
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hsq : (η^2)⁻¹ = (γ^2)⁻¹*((b:ℝ)^m)^(2*α) := by
    unfold η geomProfile
    rw [mul_pow,mul_inv,← Real.rpow_natCast ((b:ℝ)^(-(α*(m:ℝ)))) 2,← Real.rpow_mul hb₀.le,
      ← Real.rpow_neg hb₀.le,← Real.rpow_natCast b m,← Real.rpow_mul hb₀.le]
    congr 2
    push_cast
    ring
  simpa only [hsq,Finset.card_singleton,Nat.cast_one,mul_one] using E

theorem phase_all_centers_upper_recovered (b m : ℕ) (hb : 2 ≤ b) (α γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/10)) :
    Bna (geomMetric b m α γ) γ δ ≤
      ENNReal.ofReal (33*((γ^2)⁻¹*(b:ℝ)^m*Real.log ((b:ℝ)^m/δ))) := by
  classical
  let S : Finset (Fin m → Fin b) := Finset.univ
  let i : Fin m → Fin b := fun _ => ⟨0,by omega⟩
  have E := phase_fixed_log_budget_recovered S ⟨i,by simp [S]⟩
    (geomMetric b m α γ) γ δ γ 0 hδ ⟨hγ.1,by linarith [hγ.2]⟩
    (by norm_num) (by
      intro P _ hn
      obtain ⟨j,hj⟩ := hn
      exact ⟨j,by simp [S],hj.le⟩) (by intro P hp j _; simpa using hp.2 j)
  simpa [S,Fintype.card_pi,Nat.cast_pow] using E




end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_geom_telescopes (q : ℝ) (n : ℕ) :
    (1-q)*(∑ i ∈ Finset.range n,q^i) = 1-q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem phase_decay_sum_bounds (x : ℝ) (hx : 0 < x) (m : ℕ) :
    (1+min (m:ℝ) x⁻¹)/3 ≤ (∑ i ∈ Finset.range (m+1),(Real.exp (-x))^i) ∧
    (∑ i ∈ Finset.range (m+1),(Real.exp (-x))^i) ≤ 1+min (m:ℝ) x⁻¹ := by
  let q := Real.exp (-x)
  let n := m+1
  let S := ∑ i ∈ Finset.range n, q^i
  let y := min (m:ℝ) x⁻¹
  change (1+y)/3 ≤ S ∧ S ≤ 1+y
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgap : 0 < 1-q := sub_pos.mpr hq1
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hnE : (n:ℝ) = (m:ℝ)+1 := by simp [n]
  have hS0 : 1 ≤ S := by
    unfold S
    rw [← pow_zero q]
    exact Finset.single_le_sum (f := fun i : ℕ => q^i) (a := 0) (fun i _ => pow_nonneg hq.le _) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  have hS1 : S ≤ (n:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) :=
        Finset.sum_le_sum (fun i _ => pow_le_one₀ hq.le hq1.le)
      _ = _ := by simp
  have H := phase_geom_telescopes q n
  change (1-q)*S = 1-q^n at H
  have hg1 : 1-q ≤ x := by
    have := Real.add_one_le_exp (-x)
    dsimp [q]; linarith
  have eg : 0 < 1+(n:ℝ)*x := by positivity
  have hSbound : (n:ℝ)/(1+(n:ℝ)*x) ≤ S := by
    have hQ : q^n ≤ (1+(n:ℝ)*x)⁻¹ := by
      rw [show q^n = (Real.exp ((n:ℝ)*x))⁻¹ by
        dsimp [q]; rw [← Real.exp_nat_mul,show (n:ℝ)*(-x) = -((n:ℝ)*x) by ring,Real.exp_neg]]
      exact (inv_le_inv₀ (Real.exp_pos _) eg).2 (by linarith [Real.add_one_le_exp ((n:ℝ)*x)])
    have F : (n:ℝ)*x/(1+(n:ℝ)*x) ≤ 1-q^n := by
      calc
        _ = 1-(1+(n:ℝ)*x)⁻¹ := by field_simp [eg.ne']; ring
        _ ≤ _ := sub_le_sub_left hQ _
    have G := (show (1-q)*S ≤ x*S from mul_le_mul_of_nonneg_right hg1 (by linarith))
    rw [H] at G
    have E := F.trans G
    apply le_of_mul_le_mul_left _ hx
    calc
      x*((n:ℝ)/(1+(n:ℝ)*x)) = (n:ℝ)*x/(1+(n:ℝ)*x) := by ring
      _ ≤ x*S := E
  have hSbound' : S ≤ 1+x⁻¹ := by
    have hQ : q ≤ (1+x)⁻¹ := by
      dsimp [q]; rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 (by linarith [Real.add_one_le_exp x])
    have hd : 0 < 1+x := by positivity
    have B : x/(1+x) ≤ 1-q := by
      calc
        _ = 1-(1+x)⁻¹ := by field_simp [hd.ne']; ring
        _ ≤ _ := sub_le_sub_left hQ _
    have E := mul_le_mul_of_nonneg_right B (by linarith [hS0] : 0 ≤ S)
    rw [H] at E
    have F : x/(1+x)*S ≤ 1 := E.trans (sub_le_self _ (pow_nonneg hq.le _))
    apply le_of_mul_le_mul_left _ (div_pos hx hd)
    calc
      _ ≤ 1 := F
      _ = (x/(1+x))*(1+x⁻¹) := by field_simp [hx.ne',hd.ne']; ring
  have hyN : y ≤ (n:ℝ) := (min_le_left _ _).trans (by rw [hnE]; linarith)
  have hyx : y*x ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right (m:ℝ) x⁻¹) hx.le).trans_eq
    (inv_mul_cancel₀ hx.ne')
  have hy : y ≤ 2*((n:ℝ)/(1+(n:ℝ)*x)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ eg).mpr
    have E := mul_le_mul_of_nonneg_left hyx hn.le
    nlinarith only [E,hyN]
  constructor
  · have H := hy.trans (mul_le_mul_of_nonneg_left hSbound (by norm_num : (0:ℝ) ≤ 2))
    linarith only [H,hS0]
  · have A : S ≤ 1+(m:ℝ) := hS1.trans_eq (by rw [hnE]; ring)
    rw [add_min]
    exact le_min A hSbound'


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_exp_sub_one_le (z : ℝ) : Real.exp z-1 ≤ z*Real.exp z := by
  have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  linarith only [H]

theorem phase_decay_product (u d : ℝ) (hd : 0 < d) :
    u*Real.exp (-(d*u)) ≤ d⁻¹ := by
  have H : d*u ≤ Real.exp (d*u) := by linarith [Real.add_one_le_exp (d*u)]
  have J := mul_le_mul_of_nonneg_right H (Real.exp_pos (-(d*u))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at J
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = (d*u)*Real.exp (-(d*u)) := by ring
    _ ≤ 1 := J
    _ = d*d⁻¹ := (mul_inv_cancel₀ hd.ne').symm

theorem phase_shallow_correlation (u a z : ℝ) (hu : 0 ≤ u) (ha : a ∈ Set.Icc (0:ℝ) (1/4))
    (hz : z ≤ a*u) :
    Real.exp (-u/2)*(Real.exp z-1) ≤ 4*a := by
  have hz' : z ≤ u/4 := hz.trans (by
    have H := mul_le_mul_of_nonneg_right ha.2 hu
    linarith only [H])
  have h : Real.exp (z-u/2) ≤ Real.exp (-(1/4*u)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (-u/2)*(z*Real.exp z) :=
      mul_le_mul_of_nonneg_left (phase_exp_sub_one_le z) (Real.exp_pos _).le
    _ ≤ Real.exp (-u/2)*((a*u)*Real.exp z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = (a*u)*Real.exp (z-u/2) := by rw [show -u/2 = -(u/2) by ring,Real.exp_sub,Real.exp_neg,div_eq_mul_inv]; ring
    _ ≤ (a*u)*Real.exp (-(1/4*u)) := mul_le_mul_of_nonneg_left h (mul_nonneg ha.1 hu)
    _ = a*(u*Real.exp (-(1/4*u))) := by ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left (phase_decay_product u (1/4) (by norm_num)) ha.1
      norm_num at H
      linarith only [H]

theorem phase_deep_correlation (u a ε z : ℝ) (ha : 0 ≤ a) (he : 0 < ε)
    (hz : z ≤ a*u*Real.exp (-(ε/2*u))) :
    Real.exp z-1 ≤ Real.exp (a*(ε/2)⁻¹)-1 := by
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  rw [mul_assoc] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left (phase_decay_product u (ε/2) (by positivity)) ha)

theorem phase_split_correlation {ι : Type} [Fintype ι] [DecidableEq ι]
    (low : Finset ι) (w z : ι → ℝ) (u a ε : ℝ)
    (hu : 0 ≤ u) (ha : a ∈ Set.Icc (0:ℝ) (1/4)) (he : 0 < ε)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i,w i ≤ 1) (hL : (∑ i ∈ low,w i) ≤ Real.exp (-u/2))
    (hLow : ∀ i ∈ low, z i ≤ a*u)
    (hHigh : ∀ i ∉ low, z i ≤ a*u*Real.exp (-(ε/2*u))) :
    (∑ i,w i*(Real.exp (z i)-1)) ≤ 4*a+(Real.exp (a*(ε/2)⁻¹)-1) := by
  classical
  let high := Finset.univ \ low
  let B := Real.exp (a*(ε/2)⁻¹)-1
  let A := Real.exp (a*u)-1
  have hB : 0 ≤ B := by unfold B; exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha.1 (inv_nonneg.mpr (by linarith))))
  have hA : 0 ≤ A := by unfold A; exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha.1 hu))
  have upperLow : (∑ i ∈ low, w i*(Real.exp (z i)-1)) ≤ 4*a := by
    calc
      _ ≤ ∑ i ∈ low, w i*A := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr (hLow i hi)) _) (hw i)
      _ = (∑ i ∈ low,w i)*A := by rw [Finset.sum_mul]
      _ ≤ Real.exp (-u/2)*A := mul_le_mul_of_nonneg_right hL hA
      _ ≤ _ := phase_shallow_correlation u a (a*u) hu ha le_rfl
  have hHi : (∑ i ∈ high,w i) ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ high) (fun i _ _ => hw i)).trans hW
  have upperHigh : (∑ i ∈ high,w i*(Real.exp (z i)-1)) ≤ B := by
    calc
      _ ≤ ∑ i ∈ high, w i*B := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left
          (phase_deep_correlation u a ε (z i) ha.1 he (hHigh i (Finset.mem_sdiff.1 hi).2)) (hw i)
      _ = (∑ i ∈ high,w i)*B := by rw [Finset.sum_mul]
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hHi hB
  have dis : Disjoint low high := Finset.disjoint_sdiff
  have cover : low ∪ high = Finset.univ := by ext i; simp [high]
  rw [← cover,Finset.sum_union dis]
  exact add_le_add upperLow upperHigh




end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_split_rate (ε : ℝ) (he : 0 < ε) :
    let a := min (1/72:ℝ) (ε/72)
    0 < a ∧ a ≤ 1/4 ∧ 4*a+(Real.exp (a*(ε/2)⁻¹)-1) ≤ 2/9 := by
  intro a
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have h1 : a ≤ 1/72 := min_le_left _ _
  have h2 : a ≤ ε/72 := min_le_right _ _
  have H : a*(ε/2)⁻¹ ≤ 1/36 := by
    refine (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (by positivity))).trans_eq ?_
    field_simp [he.ne']; norm_num
  have E : Real.exp (1/36:ℝ) ≤ 18/17 := by
    refine (Real.exp_bound' (x := (1/36:ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have J := (Real.exp_le_exp.mpr H).trans E
  exact ⟨ha,by linarith,by linarith⟩


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_level_mass_recovered (b : ℕ) (n : ℕ) :
    (∑ s ∈ Finset.range (n+1), levCount b s) = (b:ℝ)^n := by
  induction n with
  | zero => simp [levCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, levCount, if_neg (Nat.succ_ne_zero n)]
    simp only [Nat.succ_sub_one]
    ring

theorem phase_level_nonneg_recovered (b : ℕ) (hb : 2 ≤ b) (s : ℕ) :
    0 ≤ levCount b s := by
  cases s with
  | zero => simp [levCount]
  | succ s =>
    simp only [levCount, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, pow_succ]
    have h : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have H := mul_le_mul_of_nonneg_left h (pow_nonneg (show (0:ℝ) ≤ b by positivity) s)
    linarith

theorem phase_exp_decay_psi_recovered (b m : ℕ) (hb : 2 ≤ b) (g : ℕ → ℝ)
    (ε U J : ℝ) (he : 0 < ε) (hU : 0 ≤ U)
    (hK : ∀ s ≤ m, corrK b m g s ≤ J*Real.exp (-(ε*Real.log (b:ℝ)*(s:ℝ))))
    (hJ : U*J ≤ min (1/72:ℝ) (ε/72)*Real.log ((b:ℝ)^m)) :
    corrPsi b m g U ≤ 2/9 := by
  classical
  let k := (b:ℝ)^m
  let u := Real.log k
  let a := min (1/72:ℝ) (ε/72)
  let low := Finset.univ.filter (fun s : Fin (m+1) => (s:ℕ) ≤ m/2)
  let w (s : Fin (m+1)) := levCount b s / k
  let z (s : Fin (m+1)) := U*corrK b m g s
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : (0:ℝ) < b := zero_lt_one.trans_le hb'
  have hk : 0 < k := pow_pos hb0 m
  have hl : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg hb'
  have hu' : u = (m:ℝ)*Real.log (b:ℝ) := Real.log_pow _ _
  have hu : 0 ≤ u := hu' ▸ mul_nonneg (Nat.cast_nonneg _) hl
  obtain ⟨ha, ha4, hconst⟩ := phase_split_rate ε he
  have hW : (∑ s, w s) = 1 := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun n => levCount b n / k), ← Finset.sum_div, phase_level_mass_recovered]
    exact div_self hk.ne'
  have hLowSum : (∑ s ∈ low, w s) ≤ Real.exp (-u/2) := by
    have hN : m/2+1 ≤ m+1 := by omega
    unfold low w
    rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun n => if n ≤ m/2 then levCount b n / k else 0)]
    rw [← Finset.sum_filter]
    have hFilter : (Finset.range (m+1)).filter (fun s => s ≤ m/2) = Finset.range (m/2+1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hFilter, ← Finset.sum_div, phase_level_mass_recovered]
    rw [← Real.exp_log (pow_pos hb0 (m/2)), ← Real.exp_log hk, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [show Real.log k = (m:ℝ)*Real.log (b:ℝ) from hu', Real.log_pow, hu']
    have hh : (↑(m/2):ℝ) ≤ (m:ℝ)/2 := by
      have hh' : 2*(m/2) ≤ m := by omega
      exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast (show m/2*2 ≤ m by omega))
    nlinarith only [mul_le_mul_of_nonneg_right hh hl]
  have hz (s : Fin (m+1)) :
      z s ≤ a*u*Real.exp (-(ε*Real.log (b:ℝ)*(s:ℝ))) := by
    have hs : (s:ℕ) ≤ m := by omega
    calc
      z s ≤ U*(J*Real.exp (-(ε*Real.log (b:ℝ)*(s:ℝ)))) :=
        mul_le_mul_of_nonneg_left (hK s hs) hU
      _ = (U*J)*Real.exp (-(ε*Real.log (b:ℝ)*(s:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le
  have hzLow (s : Fin (m+1)) (_ : s ∈ low) : z s ≤ a*u := by
    apply (hz s).trans
    have E : Real.exp (-(ε*Real.log (b:ℝ)*(s:ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg he.le hl) (by positivity)))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left E (mul_nonneg ha.le hu)
  have hzHigh (s : Fin (m+1)) (hs : s ∉ low) :
      z s ≤ a*u*Real.exp (-(ε/2*u)) := by
    apply (hz s).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le hu)
    apply Real.exp_le_exp.mpr
    have hNat : m ≤ 2*(s:ℕ) := by
      have : ¬ (s:ℕ) ≤ m/2 := by simpa [low] using hs
      omega
    have hHalf : (m:ℝ)/2 ≤ (s:ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show m ≤ (s:ℕ)*2 by omega)
    have H := mul_le_mul_of_nonneg_left hHalf (mul_nonneg he.le hl)
    rw [hu']
    nlinarith only [H]
  have H := phase_split_correlation low w z u a ε hu ⟨ha.le,ha4⟩ he
    (fun s => div_nonneg (phase_level_nonneg_recovered b hb s) hk.le) hW.le hLowSum hzLow hzHigh
  apply le_trans _ (H.trans hconst)
  unfold corrPsi
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [w,z]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (1 / k) * _ ≤ _
  rw [div_eq_mul_inv, one_mul, div_eq_mul_inv]
  ring_nf
  exact le_rfl


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_q_sum_bound_recovered (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n,q^i) ≤ (1-q)⁻¹ := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq1)
  rw [phase_geom_telescopes, mul_inv_cancel₀ (sub_ne_zero.mpr hq1.ne')]
  exact sub_le_self _ (pow_nonneg hq _)

theorem phase_geom_corrK_recovered (b m : ℕ) (hb : 2 ≤ b) (α γ : ℝ)
    (hα : 1/2 < α) (hγ : 0 ≤ γ) :
    let ε := min α (2*α-1)/2
    let q := Real.exp (-Real.log (b:ℝ)*ε)
    ∀ s ≤ m, corrK b m (geomProfile b α γ) s ≤
      ((1+3*(1-q)⁻¹)*γ^2)*Real.exp (-(ε*Real.log (b:ℝ)*(s:ℝ))) := by
  intro ε q s hs
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0:ℝ) < b := zero_lt_one.trans hb'
  have hl : 0 < Real.log (b:ℝ) := Real.log_pos hb'
  have he : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have he1 : 2*ε ≤ α := by
    have H := min_le_left α (2*α-1)
    dsimp [ε]; linarith
  have he2 : ε ≤ 2*α-1 := by
    have H := min_le_right α (2*α-1)
    dsimp [ε]; linarith
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    change -Real.log (b:ℝ)*ε < 0; nlinarith only [mul_pos hl he])
  let g := geomProfile b α γ
  have hg (t : ℕ) : 0 ≤ g t := mul_nonneg hγ (Real.rpow_nonneg hb0.le _)
  have hqE (i : ℕ) : q^i = Real.exp (-(ε*Real.log (b:ℝ)*(i:ℝ))) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hqR (i : ℕ) : q^i = (b:ℝ)^(-(ε*(i:ℝ))) := by
    rw [hqE, Real.rpow_def_of_pos hb0]
    congr 1
    ring
  have self (t : ℕ) :
      (b:ℝ)^t*g t^2 ≤ γ^2*q^t := by
    have eq : (b:ℝ)^t*g t^2 = γ^2*(b:ℝ)^((1-2*α)*(t:ℝ)) := by
      unfold g geomProfile
      rw [mul_pow,← Real.rpow_natCast ((b:ℝ)^(-(α*(t:ℝ)))) 2,
        ← Real.rpow_mul hb0.le, ← Real.rpow_natCast b t]
      rw [show (b:ℝ)^((t:ℝ))*(γ^2*(b:ℝ)^(-(α*(t:ℝ))*(2:ℕ))) =
        γ^2*((b:ℝ)^((t:ℝ))*(b:ℝ)^(-(α*(t:ℝ))*(2:ℕ))) by ring,
        ← Real.rpow_add hb0]
      congr 2
      push_cast
      ring
    rw [eq,hqR]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hb'.le
    nlinarith only [mul_nonneg (show 0 ≤ 2*α-1-ε by linarith) (Nat.cast_nonneg t)]
  have cross (t : ℕ) (ht : t < s) :
      g s*((b:ℝ)^t*g t) ≤ γ^2*q^s*q^(s-1-t) := by
    have H : -α*(s:ℝ)+(1-α)*(t:ℝ) ≤
        -(ε*(s:ℝ)) + -(ε*((s-1-t:ℕ):ℝ)) := by
      have ht' : (t:ℝ) ≤ s := by exact_mod_cast ht.le
      have hd : ((s-1-t:ℕ):ℝ) ≤ (s:ℝ)-(t:ℝ) := by
        have hNt : s-1-t+t ≤ s := by omega
        have hRt : ((s-1-t:ℕ):ℝ)+(t:ℝ) ≤ (s:ℝ) := by exact_mod_cast hNt
        linarith
      nlinarith only [mul_nonneg (show 0 ≤ α-2*ε by linarith) (sub_nonneg.mpr ht'),
        mul_nonneg (show 0 ≤ 2*α-1-ε by linarith) (Nat.cast_nonneg t),
        mul_le_mul_of_nonneg_left hd he.le]
    have eq : g s*((b:ℝ)^t*g t) = γ^2*(b:ℝ)^(-α*(s:ℝ)+(1-α)*(t:ℝ)) := by
      unfold g geomProfile
      rw [← Real.rpow_natCast b t]
      calc
        _ = γ^2*((b:ℝ)^(-(α*(s:ℝ)))*((b:ℝ)^(t:ℝ)*(b:ℝ)^(-(α*(t:ℝ))))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hb0,← Real.rpow_add hb0]
          congr 2
          ring
    rw [eq,hqR s,hqR (s-1-t),mul_assoc,← Real.rpow_add hb0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb'.le H) (sq_nonneg _)
  have qMono : q^m ≤ q^s := by
    calc
      q^m = q^s*q^(m-s) := by rw [← pow_add,Nat.add_sub_of_le hs]
      _ ≤ q^s*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1.le) (pow_nonneg hq.le _)
      _ = q^s := mul_one _
  have hTerminal : (b:ℝ)^m*g m^2 ≤ γ^2*q^s :=
    (self m).trans (mul_le_mul_of_nonneg_left qMono (sq_nonneg _))
  have hTail :
      (∑ t ∈ Finset.Ico s m, (b:ℝ)^t*(g t^2-g (t+1)^2)) ≤ γ^2*q^s*(1-q)⁻¹ := by
    calc
      _ ≤ ∑ t ∈ Finset.Ico s m, γ^2*q^t := Finset.sum_le_sum fun t _ =>
        (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (pow_nonneg hb0.le _)).trans (self t)
      _ = γ^2*q^s*(∑ i ∈ Finset.range (m-s),q^i) := by
        rw [Finset.sum_Ico_eq_sum_range,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (phase_q_sum_bound_recovered q hq.le hq1 _) (by positivity)
  have hCross :
      g s*(∑ t ∈ Finset.range s, (b:ℝ)^t*(g t-g (t+1))) ≤ γ^2*q^s*(1-q)⁻¹ := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ Finset.range s, γ^2*q^s*q^(s-1-t) := Finset.sum_le_sum fun t ht =>
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_self _ (hg _))
          (pow_nonneg hb0.le _)) (hg s)).trans (cross t (Finset.mem_range.mp ht))
      _ = γ^2*q^s*(∑ i ∈ Finset.range s,q^i) := by
        rw [← Finset.mul_sum,Finset.sum_range_reflect]
      _ ≤ _ := mul_le_mul_of_nonneg_left (phase_q_sum_bound_recovered q hq.le hq1 _) (by positivity)
  rw [← hqE]
  change corrK b m g s ≤ _
  unfold corrK
  nlinarith only [hTerminal,hTail,hCross]


end MetricMinTest.Supplement

end

section

namespace MetricMinTest.Supplement
theorem phase_geom_psi_threshold_recovered (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : 1/2 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0:ℝ) (1/4) →
      let k := (b:ℝ)^m
      let T := c*((γ^2)⁻¹*k*Real.log k)
      0 < T ∧ corrPsi b m (geomProfile b α γ) (2*(1-γ^2)⁻¹*T/k) ≤ 2/9 := by
  let ε := min α (2*α-1)/2
  let q := Real.exp (-Real.log (b:ℝ)*ε)
  let a := min (1/72:ℝ) (ε/72)
  let j := 1+3*(1-q)⁻¹
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : (0:ℝ) < b := zero_lt_one.trans hb'
  have hl : 0 < Real.log (b:ℝ) := Real.log_pos hb'
  have he : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by
    change -Real.log (b:ℝ)*ε < 0
    nlinarith only [mul_pos hl he])
  have hj : 0 < j := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hq.le)))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  refine ⟨a/(3*j), div_pos ha (by positivity),?_⟩
  intro m hm γ hγ k T
  have hk : 0 < k := pow_pos hb₀ m
  have hkLog : 0 < Real.log k := by
    change 0 < Real.log ((b:ℝ)^m)
    rw [Real.log_pow]
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hg := sq_pos_of_pos hγ.1
  have hsmall : γ^2 ≤ 1/16 := by nlinarith [hγ.1,hγ.2]
  have hg1 : 0 < 1-γ^2 := by linarith only [hsmall]
  have hT : 0 < T := by
    change 0 < (a/(3*j))*((γ^2)⁻¹*k*Real.log k)
    positivity
  refine ⟨hT, phase_exp_decay_psi_recovered b m hb (geomProfile b α γ)
    ε (2*(1-γ^2)⁻¹*T/k) (j*γ^2) he (by positivity) ?_ ?_⟩
  · exact phase_geom_corrK_recovered b m hb α γ hα hγ.1.le
  · have H : 2*(1-γ^2)⁻¹ ≤ 3 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hg1).mpr (by linarith only [hsmall])
    change (2*(1-γ^2)⁻¹*T/k) * (j*γ^2) ≤ a*Real.log k
    calc
      _ = (2*(1-γ^2)⁻¹)*(a*Real.log k/3) := by
        change (2*(1-γ^2)⁻¹*((a/(3*j))*((γ^2)⁻¹*k*Real.log k))/k)*(j*γ^2) = _
        field_simp [hk.ne',hj.ne',hγ.1.ne',hg1.ne'] <;> ring
      _ ≤ 3*(a*Real.log k/3) := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by ring


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_min_rescale (m y z : ℝ) (hm : 0 ≤ m) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min 1 z * (1+min m y) ≤ 1+min m (z*y) ∧
    1+min m (z*y) ≤ max 1 z * (1+min m y) := by
  let c := min 1 z
  let C := max 1 z
  have hc : 0 ≤ c := le_min (by norm_num) hz
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcz : c ≤ z := min_le_right _ _
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCz : z ≤ C := le_max_right _ _
  constructor
  · have H : c*min m y ≤ min m (z*y) := by
      apply le_min
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hm)
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans
          (mul_le_mul_of_nonneg_right hcz hy)
    simpa [mul_add,c] using add_le_add hc1 H
  · have H : min m (z*y) ≤ C*min m y := by
      by_cases h : m ≤ y
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hm)
      · rw [min_eq_right (le_of_not_ge h)]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hCz hy)
    simpa [mul_add,C] using add_le_add hC1 H

theorem phase_weighted_sum_bounds (q w : ℝ) (hq : 0 ≤ q) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (m : ℕ) :
    let S := ∑ i ∈ Finset.range (m+1),q^i
    let A := q^m + w*(∑ i ∈ Finset.range m,q^i)
    let B := 1 + w*(∑ i ∈ Finset.range m,q^(i+1))
    w*S ≤ A ∧ A ≤ S ∧ w*S ≤ B ∧ B ≤ S := by
  intro S A B
  have hA : S = (∑ i ∈ Finset.range m,q^i)+q^m := Finset.sum_range_succ _ _
  have hB : S = 1+∑ i ∈ Finset.range m,q^(i+1) := by
    unfold S
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsum : 0 ≤ ∑ i ∈ Finset.range m,q^i := Finset.sum_nonneg fun i _ => pow_nonneg hq _
  have hsum' : 0 ≤ ∑ i ∈ Finset.range m,q^(i+1) := Finset.sum_nonneg fun i _ => pow_nonneg hq _
  have hqM : 0 ≤ q^m := pow_nonneg hq _
  refine ⟨?_,?_,?_,?_⟩
  · rw [hA]
    unfold A
    rw [mul_add]
    linarith only [mul_le_mul_of_nonneg_right hw₁ hqM]
  · rw [hA]
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hw₁ hsum]
  · rw [hB]
    unfold B
    rw [mul_add,mul_one]
    linarith
  · rw [hB]
    unfold B
    linarith only [mul_le_mul_of_nonneg_right hw₁ hsum']

theorem phase_uniform_shape (b : ℝ) (hb : 2 ≤ b) (t : ℝ) (ht : 0 < t) (m : ℕ) :
    let q := Real.exp (-(Real.log b*t))
    let w := 1-b⁻¹
    let y := 1+min (m:ℝ) t⁻¹
    let c := (min 1 (Real.log b)⁻¹)/6
    let C := max 1 (Real.log b)⁻¹
    let A := q^m+w*(∑ i ∈ Finset.range m,q^i)
    let B := 1+w*(∑ i ∈ Finset.range m,q^(i+1))
    0 < c ∧ 0 < C ∧ c*y ≤ A ∧ A ≤ C*y ∧ c*y ≤ B ∧ B ≤ C*y := by
  intro q w y c C A B
  have hlog : 0 < Real.log b := Real.log_pos (by linarith)
  have hb₀ : 0 < b := by linarith
  have hw : (1/2:ℝ) ≤ w := by
    have H : b⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ hb₀ (by norm_num)).2 hb
    norm_num at H
    dsimp [w]; linarith
  have hw' : w ≤ 1 := by dsimp [w]; linarith [inv_nonneg.mpr hb₀.le]
  have hc : 0 < c := by dsimp [c]; exact div_pos (lt_min (by norm_num) (inv_pos.mpr hlog)) (by norm_num)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let S := ∑ i ∈ Finset.range (m+1),q^i
  obtain ⟨hS,hS'⟩ := phase_decay_sum_bounds (Real.log b*t) (mul_pos hlog ht) m
  have Eq : (Real.log b*t)⁻¹ = (Real.log b)⁻¹*t⁻¹ := by rw [mul_inv]
  rw [Eq] at hS hS'
  obtain ⟨hT,hT'⟩ := phase_min_rescale (m:ℝ) t⁻¹ (Real.log b)⁻¹
    (by positivity) (inv_nonneg.mpr ht.le) (inv_nonneg.mpr hlog.le)
  obtain ⟨hA,hA',hB,hB'⟩ := phase_weighted_sum_bounds q w (Real.exp_pos _).le (by linarith) hw' m
  have low : c*y ≤ w*S := by
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => pow_nonneg (Real.exp_pos _).le _
    calc
      _ = ((min 1 (Real.log b)⁻¹)*y)/6 := by dsimp [c]; ring
      _ ≤ (1+min (m:ℝ) ((Real.log b)⁻¹*t⁻¹))/6 := by
        exact div_le_div_of_nonneg_right hT (by norm_num)
      _ ≤ (1/2:ℝ)*S := by
        change (1+min (m:ℝ) ((Real.log b)⁻¹*t⁻¹))/6 ≤ (1/2)*(∑ i ∈ Finset.range (m+1),q^i)
        linarith only [hS]
      _ ≤ _ := mul_le_mul_of_nonneg_right hw hS0
  have high : S ≤ C*y := hS'.trans hT'
  exact ⟨hc,hC,low.trans hA,hA'.trans high,low.trans hB,hB'.trans high⟩


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_sum_forward {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, f i) = ∑ i ∈ Finset.range m, f (i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega]
    rw [Finset.sum_insert (by simp),ih,Finset.sum_range_succ,add_comm]
  
theorem phase_sum_reverse {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, f i) = ∑ i ∈ Finset.range m, f (m-i) := by
  rw [phase_sum_forward,← Finset.sum_range_reflect (fun i => f (i+1)) m]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  omega

noncomputable def phaseClosedRatio (b α : ℝ) (m : ℕ) : ℝ :=
  (if α < 1/2 then b^((2*α-1)*(m:ℝ)) else 1)*
    (1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ))))

theorem phase_closed_ratio_bounds (b : ℝ) (hb : 2 ≤ b) (α : ℝ) (m : ℕ) :
    let y := 1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)
    let c := (min 1 (Real.log b)⁻¹)/6
    let C := max 1 (Real.log b)⁻¹
    0 < c ∧ 0 < C ∧ c*y ≤ phaseClosedRatio b α m ∧ phaseClosedRatio b α m ≤ C*y := by
  intro y c C
  have hb₀ : 0 < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos (by linarith)
  have hc : 0 < c := by dsimp [c]; exact div_pos (lt_min (by norm_num) (inv_pos.mpr hlog)) (by norm_num)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hw : (1/2:ℝ) ≤ 1-b⁻¹ := by
    have H : b⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ hb₀ (by norm_num)).2 hb
    norm_num at H; linarith
  refine ⟨hc,hC,?_⟩
  rcases lt_trichotomy α (1/2) with hα | rfl | hα
  · let t := 1-2*α
    have ht : 0 < t := by dsimp [t]; linarith
    let q := Real.exp (-(Real.log b*t))
    have Q (i : ℕ) : q^i = b^(-t*(i:ℝ)) := by
      dsimp [q]
      rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hb₀]
      congr 1
      ring
    obtain ⟨_,_,hA,hA',_,_⟩ := phase_uniform_shape b hb t ht m
    have hy : y = 1+min (m:ℝ) t⁻¹ := by unfold y; rw [if_neg hα.ne,abs_of_pos ht]
    have hr : phaseClosedRatio b α m = q^m+(1-b⁻¹)*(∑ i ∈ Finset.range m,q^i) := by
      rw [phaseClosedRatio,if_pos hα,mul_add,mul_one]
      have F : b^((2*α-1)*(m:ℝ)) = q^m := by rw [Q]; unfold t; congr 1; ring
      rw [mul_left_comm,F,Finset.mul_sum,phase_sum_reverse (fun i => q^m*b^((1-2*α)*(i:ℝ))) m]
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_range.1 hi).le
      rw [Q,Q,← Real.rpow_add hb₀,Nat.cast_sub h]
      congr 1
      unfold t
      ring
    rw [hr,hy]
    exact ⟨hA,hA'⟩
  · have A : phaseClosedRatio b (1/2) m = 1+(1-b⁻¹)*(m:ℝ) := by
      unfold phaseClosedRatio
      simp [phase_sum_forward]
    have hy : y = 1+(m:ℝ) := by simp [y]
    rw [A,hy]
    constructor
    · have hcl : c ≤ 1/2 := by
        have h := min_le_left (1:ℝ) (Real.log b)⁻¹
        dsimp [c]; linarith
      have J := mul_le_mul_of_nonneg_right hcl (show 0 ≤ (1:ℝ)+(m:ℝ) by positivity)
      have K := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg m)
      linarith only [J,K]
    · have hw' : 1-b⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr hb₀.le]
      have HC : 1 ≤ C := le_max_left _ _
      have J := mul_le_mul_of_nonneg_right HC (show 0 ≤ (1:ℝ)+(m:ℝ) by positivity)
      have K := mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg m)
      linarith only [J,K]
  · let t := 2*α-1
    have ht : 0 < t := by dsimp [t]; linarith
    let q := Real.exp (-(Real.log b*t))
    have Q (i : ℕ) : q^i = b^(-t*(i:ℝ)) := by
      dsimp [q]
      rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hb₀]
      congr 1
      ring
    obtain ⟨_,_,_,_,hB,hB'⟩ := phase_uniform_shape b hb t ht m
    have hy : y = 1+min (m:ℝ) t⁻¹ := by
      unfold y
      rw [if_neg hα.ne',abs_of_neg (by linarith : 1-2*α<0)]
      congr 2
      unfold t; ring
    have hr : phaseClosedRatio b α m = 1+(1-b⁻¹)*(∑ i ∈ Finset.range m,q^(i+1)) := by
      rw [phaseClosedRatio,if_neg (not_lt_of_ge hα.le),one_mul,phase_sum_forward]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [Q]
      congr 1
      unfold t
      ring
    rw [hr,hy]
    exact ⟨hB,hB'⟩


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_workload_ratio_eq (b α γ H F : ℝ) (hb : 2 ≤ b) (hγ : 0 < γ) (m : ℕ)
    (hH : H = b^m/(γ^2*(1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ))))))
    (hF : F = if α < 1/2 then (γ^2)⁻¹*(b^m)^(2*α) else (γ^2)⁻¹*b^m) :
    F/H = phaseClosedRatio b α m := by
  let D := 1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ)))
  have hb₀ : 0 < b := by linarith
  have hw : 0 ≤ 1-b⁻¹ := by
    have := (inv_le_inv₀ hb₀ (by norm_num : (0:ℝ) < 1)).2 (show 1 ≤ b by linarith)
    norm_num at this
    linarith
  have hD : 0 < D := by
    unfold D
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hw (Finset.sum_nonneg fun t _ => Real.rpow_nonneg hb₀.le _))
  have hk : 0 < b^m := pow_pos hb₀ _
  have hH' : H = b^m/(γ^2*D) := hH
  unfold phaseClosedRatio
  change F/H = (if α<1/2 then _ else 1)*D
  rw [hH',hF]
  split
  · have E : (b^m)^(2*α)/(b^m) = b^((2*α-1)*(m:ℝ)) := by
      rw [← Real.rpow_natCast b m,← Real.rpow_mul hb₀.le,← Real.rpow_sub hb₀]
      congr 1
      ring
    rw [← E]
    field_simp [hk.ne',hD.ne',hγ.ne']
  · field_simp [hk.ne',hD.ne',hγ.ne']

theorem phase_workload_ratio_bounds_of_formulas (b α γ H F : ℝ)
    (hb : 2 ≤ b) (hγ : 0 < γ) (m : ℕ)
    (hH : H = b^m/(γ^2*(1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ))))))
    (hF : F = if α < 1/2 then (γ^2)⁻¹*(b^m)^(2*α) else (γ^2)⁻¹*b^m) :
    let y := 1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)
    let c := (min 1 (Real.log b)⁻¹)/6
    let C := max 1 (Real.log b)⁻¹
    0 < c ∧ 0 < C ∧ c*y ≤ F/H ∧ F/H ≤ C*y := by
  rw [phase_workload_ratio_eq b α γ H F hb hγ m hH hF]
  exact phase_closed_ratio_bounds b hb α m


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement
open MetricMinTest

theorem phase_geom_isGapProfile (b m : ℕ) (hb : 2 ≤ b) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) : IsGapProfile m γ (geomProfile b α γ) := by
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  refine ⟨by simp [geomProfile],?_,?_⟩
  · intro t ht
    unfold geomProfile
    apply mul_le_mul_of_nonneg_left _ hγ.le
    apply Real.rpow_le_rpow_of_exponent_le hb₁
    push_cast
    linarith
  · unfold geomProfile
    exact mul_nonneg hγ.le (Real.rpow_nonneg (by positivity) _)

theorem phase_geom_square (b : ℕ) (α γ : ℝ) (t : ℕ) :
    (geomProfile b α γ t)^2 = γ^2 * (b:ℝ)^(-(2*α)*(t:ℝ)) := by
  unfold geomProfile
  rw [mul_pow,← Real.rpow_natCast ((b:ℝ)^(-(α*(t:ℝ)))) 2,← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

theorem phase_geom_kappa (b m : ℕ) (hb : 2 ≤ b) (α γ : ℝ) :
    kappa b m (geomProfile b α γ) =
      γ^2 * (1+(1-(b:ℝ)⁻¹)*(∑ t ∈ Finset.Icc 1 m,(b:ℝ)^((1-2*α)*(t:ℝ)))) := by
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have terms (t : ℕ) (ht : 0 < t) :
      levCount b t * (geomProfile b α γ t)^2 =
        γ^2*(1-(b:ℝ)⁻¹)*(b:ℝ)^((1-2*α)*(t:ℝ)) := by
    have B : (b:ℝ)^(t-1) = ((b:ℝ)^t)*(b:ℝ)⁻¹ := by
      conv_rhs => rw [show t = (t-1)+1 by omega,pow_succ]
      field_simp [hb₀.ne']
    rw [levCount,if_neg ht.ne',B,phase_geom_square]
    have K : (b:ℝ)^t*(b:ℝ)^(-(2*α)*(t:ℝ)) = (b:ℝ)^((1-2*α)*(t:ℝ)) := by
      rw [← Real.rpow_natCast b t,← Real.rpow_add hb₀]
      congr 1
      ring
    rw [← K]
    ring
  have E : (∑ i ∈ Finset.range m, levCount b (i+1)*(geomProfile b α γ (i+1))^2) =
      ∑ i ∈ Finset.range m, γ^2*(1-(b:ℝ)⁻¹)*(b:ℝ)^((1-2*α)*((i+1:ℕ):ℝ)) :=
    Finset.sum_congr rfl fun i _ => terms (i+1) (by omega)
  rw [kappa,Finset.sum_range_succ',E,← Finset.mul_sum,phase_sum_forward]
  rw [show levCount b 0*(geomProfile b α γ 0)^2 = γ^2 by simp [levCount,geomProfile]]
  ring

theorem phase_geom_cert_formula (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) :
    certWorkload (geomMetric b m α γ) γ =
      (if α<1/2 then (γ^2)⁻¹*((b:ℝ)^m)^(2*α) else (γ^2)⁻¹*(b:ℝ)^m) := by
  classical
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let g := geomProfile b α γ
  have hg (t : ℕ) : 0 < g t := mul_pos hγ (Real.rpow_pos_of_pos hb₀ _)
  let π (t : {t : ℕ // t ≤ m ∧ 0 < g t}) := 1/((b:ℝ)^(t:ℕ)*g t^2)
  have P (t : {t : ℕ // t ≤ m ∧ 0 < g t}) : π t = (γ^2)⁻¹*(b:ℝ)^((2*α-1)*(t:ℕ)) := by
    unfold π g
    rw [phase_geom_square,← Real.rpow_natCast b (t:ℕ)]
    have E : (b:ℝ)^((t:ℕ):ℝ)*(γ^2*(b:ℝ)^(-(2*α)*(t:ℕ))) =
        γ^2*(b:ℝ)^(-((2*α-1)*(t:ℕ))) := by
      rw [mul_left_comm,← Real.rpow_add hb₀]
      congr 2
      ring
    rw [E,Real.rpow_neg hb₀.le,one_div,mul_inv,inv_inv]
  change certWorkload (gapMetric b m g) γ = _
  rw [(proposition_4_1 b m hb hm γ hγ g (phase_geom_isGapProfile b m hb α γ hα hγ)).2]
  change (b:ℝ)^m*(⨅ t,π t) = _
  let a : {t : ℕ // t ≤ m ∧ 0 < g t} :=
    if hs : α<1/2 then ⟨m,le_rfl,hg m⟩ else ⟨0,Nat.zero_le _,hg 0⟩
  letI : Nonempty {t : ℕ // t ≤ m ∧ 0 < g t} := ⟨a⟩
  have hmin (s : {t : ℕ // t ≤ m ∧ 0 < g t}) : π a ≤ π s := by
    rw [P,P]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    apply Real.rpow_le_rpow_of_exponent_le hb₁
    by_cases H : α<1/2
    · have hsm : (s:ℕ) ≤ m := s.2.1
      have hsm' : ((s:ℕ):ℝ) ≤ m := by exact_mod_cast hsm
      have he : 2*α-1 ≤ 0 := by linarith
      simpa only [a,dif_pos H] using mul_le_mul_of_nonpos_left hsm' he
    · have he : 0 ≤ 2*α-1 := by linarith [le_of_not_gt H]
      simpa only [a,dif_neg H,Nat.cast_zero,mul_zero] using
        mul_nonneg he (show 0 ≤ ((s:ℕ):ℝ) from Nat.cast_nonneg _)
  have hbd : BddBelow (Set.range π) := ⟨π a,by rintro _ ⟨s,rfl⟩; exact hmin s⟩
  have HE : (⨅ s,π s) = π a := le_antisymm (ciInf_le hbd a) (le_ciInf hmin)
  rw [HE,P]
  by_cases H : α<1/2
  · simp only [if_pos H,a,dif_pos H]
    rw [← Real.rpow_natCast b m,← Real.rpow_mul hb₀.le,mul_left_comm,← Real.rpow_add hb₀]
    congr 2
    ring
  · simp only [if_neg H,a,dif_neg H,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one]
    ring

theorem phase_geom_info_formula (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) :
    infoWorkload (geomMetric b m α γ) γ = (b:ℝ)^m/
      (γ^2*(1+(1-(b:ℝ)⁻¹)*(∑ t ∈ Finset.Icc 1 m,(b:ℝ)^((1-2*α)*(t:ℝ))))) := by
  unfold geomMetric
  rw [(proposition_4_1 b m hb hm γ hγ _ (phase_geom_isGapProfile b m hb α γ hα hγ)).1,
    phase_geom_kappa b m hb α γ]

theorem phase_geom_uniform_ratio (b : ℕ) (hb : 2 ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0:ℝ) (1/4) →
        c*(1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)) ≤
          certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ∧
        certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ≤
          C*(1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hl : 0 < Real.log (b:ℝ) := Real.log_pos (by linarith)
  refine ⟨min 1 (Real.log (b:ℝ))⁻¹/6,max 1 (Real.log (b:ℝ))⁻¹,
    div_pos (lt_min zero_lt_one (inv_pos.mpr hl)) (by norm_num),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro α hα m hm γ hγ
  exact (phase_workload_ratio_bounds_of_formulas (b:ℝ) α γ _ _ hb' hγ.1 m
    (phase_geom_info_formula b m hb hm α γ hα hγ.1)
    (phase_geom_cert_formula b m hb hm α γ hα hγ.1)).2.2




end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement
open MetricMinTest

theorem phase_geom_info_pos (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) :
    0 < infoWorkload (geomMetric b m α γ) γ := by
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hw : 0 ≤ 1-(b:ℝ)⁻¹ := by
    have H := (inv_le_inv₀ hb₀ (by norm_num : (0:ℝ) < 1)).2 (show (1:ℝ) ≤ b by
      exact_mod_cast (show 1 ≤ b by omega))
    norm_num at H
    linarith
  rw [phase_geom_info_formula b m hb hm α γ hα hγ]
  exact div_pos (pow_pos hb₀ _) (mul_pos (sq_pos_of_pos hγ) (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hw (Finset.sum_nonneg fun i _ => Real.rpow_nonneg hb₀.le _))))

theorem phase_offcritical_workloads (b : ℕ) (hb : 2 ≤ b) (α : ℝ)
    (hα : 0 < α) (hne : α ≠ 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0:ℝ) (1/4) →
        c * infoWorkload (geomMetric b m α γ) γ ≤ certWorkload (geomMetric b m α γ) γ ∧
        certWorkload (geomMetric b m α γ) γ ≤ C*infoWorkload (geomMetric b m α γ) γ := by
  obtain ⟨c,C,hc,hC,H⟩ := phase_geom_uniform_ratio b hb
  let R := 1+|1-2*α|⁻¹
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (abs_nonneg _))
  refine ⟨c,C*R,hc,mul_pos hC hR,?_⟩
  intro m hm γ hγ
  have hP := phase_geom_info_pos b m hb hm α γ hα hγ.1
  obtain ⟨hl,hu⟩ := H α hα m hm γ hγ
  rw [if_neg hne] at hl hu
  constructor
  · apply (le_div_iff₀ hP).mp
    have h := mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ 1+min (m:ℝ) |1-2*α|⁻¹ from
        le_add_of_nonneg_right (le_min (Nat.cast_nonneg _) (inv_nonneg.mpr (abs_nonneg _)))) hc.le
    exact (by simpa only [mul_one] using h : c ≤ _).trans hl
  · apply (div_le_iff₀ hP).mp
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change 1+min (m:ℝ) |1-2*α|⁻¹ ≤ 1+|1-2*α|⁻¹
    linarith [min_le_right (m:ℝ) |1-2*α|⁻¹]


end MetricMinTest.Supplement

end

section

open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem phase_info_lower_na_recovered (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ δ : ℝ)
    (hα : 0 < α) (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/10)) (T : ℝ)
    (hT : 0 < T) (hΨ : corrPsi b m (geomProfile b α γ) (2*(1-γ^2)⁻¹*T/(b:ℝ)^m) ≤ 2/9) :
    ENNReal.ofReal (11/20*T) ≤ Cna (geomMetric b m α γ) γ δ ∧
    ENNReal.ofReal (infoWorkload (geomMetric b m α γ) γ*Real.log (1/δ)/8) ≤
      Cna (geomMetric b m α γ) γ δ := by
  obtain ⟨_,_,Hl,Hi⟩ := theorem_4_5 b m hb hm γ δ hγ ⟨hδ.1,by linarith [hδ.2]⟩
    _ (phase_geom_isGapProfile b m hb α γ hα hγ.1) T hT hΨ
  exact ⟨Hl hδ.2,Hi⟩

theorem phase_info_lower_na_exists_recovered (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ δ : ℝ)
    (hα : 0 < α) (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/10)) :
    ENNReal.ofReal (infoWorkload (geomMetric b m α γ) γ*Real.log (1/δ)/8) ≤
      Cna (geomMetric b m α γ) γ δ := by
  let f (T : ℝ) := corrPsi b m (geomProfile b α γ) (2*(1-γ^2)⁻¹*T/(b:ℝ)^m)
  have f0 : f 0 = 0 := by simp [f,corrPsi]
  have hf : Continuous f := by unfold f corrPsi; fun_prop
  have E : ∀ᶠ T in nhds (0:ℝ), f T < 2/9 :=
    hf.continuousAt.eventually_lt continuousAt_const (by rw [f0]; norm_num)
  obtain ⟨r,hr,hB⟩ := Metric.eventually_nhds_iff_ball.mp E
  let T := r/2
  have hT : 0 < T := by dsimp [T]; positivity
  have hTr : T ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos hT]
    dsimp [T]
    linarith
  exact (phase_info_lower_na_recovered b m hb hm α γ δ hα hγ hδ T hT (hB T hTr).le).2

theorem phase_sub_lower_recovered (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : 0 < α)
    (hsub : α < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ,
      γ ∈ Set.Ioc (0:ℝ) (1/4) → δ ∈ Set.Ioc (0:ℝ) (1/10) →
      ENNReal.ofReal (c*((γ^2)⁻¹*((b:ℝ)^m)^(2*α)*Real.log (1/δ))) ≤
        Cna (geomMetric b m α γ) γ δ := by
  obtain ⟨p,Q,hp,hQ,Hoff⟩ := phase_offcritical_workloads b hb α hα hsub.ne
  refine ⟨1/(8*Q),by positivity,?_⟩
  intro m hm γ δ hγ hδ
  have Hi := phase_info_lower_na_exists_recovered b m hb hm α γ δ hα hγ hδ
  have F := phase_geom_cert_formula b m hb hm α γ hα hγ.1
  rw [if_pos hsub] at F
  rw [← F]
  apply le_trans _ Hi
  apply ENNReal.ofReal_le_ofReal
  have hL : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have H := mul_le_mul_of_nonneg_right (Hoff m hm γ hγ).2 hL
  apply le_of_mul_le_mul_left _ (show 0 < 8*Q by positivity)
  field_simp [hQ.ne'] <;> nlinarith only [H]

theorem phase_super_lower_recovered (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hsuper : 1/2 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ,
      γ ∈ Set.Ioc (0:ℝ) (1/4) → δ ∈ Set.Ioc (0:ℝ) (1/10) →
      ENNReal.ofReal (c*((γ^2)⁻¹*(b:ℝ)^m*Real.log ((b:ℝ)^m/δ))) ≤
        Cna (geomMetric b m α γ) γ δ := by
  have hα : 0 < α := by linarith
  obtain ⟨p,Q,hp,hQ,Hoff⟩ := phase_offcritical_workloads b hb α hα hsuper.ne'
  obtain ⟨r,hr,Hr⟩ := phase_geom_psi_threshold_recovered b hb α hsuper
  let h := min (11/20*r) (1/(8*Q))
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  refine ⟨h/2,by positivity,?_⟩
  intro m hm γ δ hγ hδ
  let k := (b:ℝ)^m
  let F := (γ^2)⁻¹*k
  let H := infoWorkload (geomMetric b m α γ) γ
  let L := Real.log (1/δ)
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hk : 0 < k := pow_pos hb₀ _
  have hK : 0 ≤ Real.log k := by
    apply Real.log_nonneg
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have X := phase_geom_cert_formula b m hb hm α γ hα hγ.1
  rw [if_neg hsuper.not_gt] at X
  have hFH : F ≤ Q*H := by change (γ^2)⁻¹*(b:ℝ)^m ≤ Q*H; rw [← X]; exact (Hoff m hm γ hγ).2
  obtain ⟨hT,hpsi⟩ := Hr m hm γ hγ
  obtain ⟨lowerK,lowerL⟩ := phase_info_lower_na_recovered b m hb hm α γ δ hα hγ hδ _ hT hpsi
  change ENNReal.ofReal (11/20*(r*(F*Real.log k))) ≤ _ at lowerK
  change ENNReal.ofReal (H*L/8) ≤ _ at lowerL
  have h1 : h*(F*Real.log k) ≤ 11/20*(r*(F*Real.log k)) := by
    have H := mul_le_mul_of_nonneg_right (min_le_left (11/20*r) (1/(8*Q)))
      (mul_nonneg hF hK)
    linarith only [H]
  have h2 : h*(F*L) ≤ H*L/8 := by
    calc
      _ ≤ (1/(8*Q))*(F*L) := mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hF hL)
      _ ≤ (1/(8*Q))*((Q*H)*L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFH hL) (by positivity)
      _ = _ := by field_simp [hQ.ne'] <;> ring
  have logE : Real.log (k/δ) = Real.log k+L := by
    dsimp [L]
    rw [Real.log_div hk.ne' hδ.1.ne',Real.log_div one_ne_zero hδ.1.ne',Real.log_one]
    ring
  change ENNReal.ofReal (h/2*(F*Real.log (k/δ))) ≤ _
  rw [logE]
  have HA : ENNReal.ofReal (h*(F*Real.log k)) ≤ Cna (geomMetric b m α γ) γ δ :=
    (ENNReal.ofReal_le_ofReal h1).trans lowerK
  have HB : ENNReal.ofReal (h*(F*L)) ≤ Cna (geomMetric b m α γ) γ δ :=
    (ENNReal.ofReal_le_ofReal h2).trans lowerL
  let x := h*(F*Real.log k)
  let y := h*(F*L)
  have HM : h/2*(F*(Real.log k+L)) ≤ max x y := by
    calc
      _ = (x+y)/2 := by dsimp [x,y]; ring
      _ ≤ _ := by linarith only [le_max_left x y,le_max_right x y]
  refine (ENNReal.ofReal_le_ofReal HM).trans ?_
  rw [ENNReal.ofReal_max]
  exact max_le HA HB



end MetricMinTest.Supplement

end

section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
noncomputable def signedBern (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1-p) • Measure.dirac (-1)

theorem signedBern_probability {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (signedBern p) := by
  constructor
  simp [signedBern, Measure.add_apply, Measure.smul_apply,
    ←ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]

theorem signedBern_support (p : ℝ) : signedBern p ({(-1:ℝ),1} : Set ℝ)ᶜ = 0 := by
  have H : MeasurableSet (({(-1:ℝ),1} : Set ℝ)ᶜ) := by measurability
  simp [signedBern,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ H]

theorem signedBern_mean {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ x, x ∂signedBern p) = 2*p-1 := by
  letI : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac (1:ℝ)) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  letI : IsFiniteMeasure (ENNReal.ofReal (1-p) • Measure.dirac (-1:ℝ)) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal p • Measure.dirac 1) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have h2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1-p) • Measure.dirac (-1)) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [signedBern,integral_add_measure h1 h2]
  simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  ring

noncomputable def signedInstance {V : Type} (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) : Instance V where
  law i := signedBern (q i)
  isProb i := signedBern_probability (hq i)
  support i := by
    refine le_antisymm ((measure_mono ?_).trans (signedBern_support (q i)).le) bot_le
    intro x h hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> exact h (by norm_num)

@[simp] theorem signed_instance_mean {V : Type} (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (i : V) : (signedInstance q hq).mean i = 2*q i-1 := signedBern_mean (hq i)

theorem phase_adaptive_cost_order_recovered {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ)
    (γ δ : ℝ) : Cstar d γ δ ≤ Bstar d γ δ := by
  classical
  unfold Bstar
  refine le_iInf fun N => le_iInf fun ⟨T,hT,hN⟩ => ?_
  unfold Cstar
  refine (iInf_le _ T).trans ((iInf_le _ hT).trans ?_)
  refine iSup_le fun P => iSup_le fun _ => ?_
  letI : IsProbabilityMeasure T.μξ := hT.1
  letI : IsProbabilityMeasure (streamLaw P) := by
    unfold streamLaw
    infer_instance
  calc
    _ ≤ ∫⁻ _ , (N:ENNReal) ∂(T.μξ.prod (streamLaw P)) := by
      apply lintegral_mono
      intro p
      have E : (((N:ℕ∞):ENNReal)) = (N:ENNReal) := by simp
      rw [← E,ENat.toENNReal_le]
      exact hN p.1 p.2
    _ = _ := by simp

theorem phase_adaptive_info_lower_recovered {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (d0 : ∀ i j, 0 ≤ d i j)
    (γ δ : ℝ) (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    ENNReal.ofReal (infoWorkload d γ * Real.log (1/δ)/8) ≤ Cstar d γ δ := by
  classical
  let p (_ : ι) := (1+γ)/2
  have hp (i : ι) : p i ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [p]
    exact ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
  let P := signedInstance p hp
  have Pmean (i : ι) : P.mean i = γ := by dsimp [P]; rw [signed_instance_mean]; dsimp [p]; ring
  have Ppos : IsPositive d γ P :=
    ⟨fun i j => by simpa [Pmean] using d0 i j, fun i => (Pmean i).ge⟩
  have Plaw (i : ι) : P.law i = signedBernoulli γ := by
    change signedBern (p i) = _
    unfold signedBern signedBernoulli p
    rw [show 1-(1+γ)/2 = (1-γ)/2 by ring]
  unfold Cstar
  refine le_iInf fun T => le_iInf fun hT => ?_
  have HH := theorem_3_1 d hd γ δ hγ hδ T hT P Plaw
  let L (Q : Instance ι) : ENNReal := ⨆ _ : IsPositive d γ Q, ∫⁻ z,
    ((T.stopTime z.1 z.2 : ℕ∞):ENNReal) ∂(T.μξ.prod (streamLaw Q))
  have HL : (∫⁻ z, ((T.stopTime z.1 z.2 : ℕ∞):ENNReal) ∂(T.μξ.prod (streamLaw P))) ≤ L P :=
    le_iSup (fun _ : IsPositive d γ P => ∫⁻ z,
      ((T.stopTime z.1 z.2 : ℕ∞):ENNReal) ∂(T.μξ.prod (streamLaw P))) Ppos
  exact ((ENNReal.ofReal_le_ofReal HH.2).trans HH.1).trans (HL.trans (le_iSup L P))

theorem phase_adaptive_offcritical_recovered (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : 0 < α)
    (hne : α ≠ 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ,
      γ ∈ Set.Ioc (0:ℝ) (1/4) → δ ∈ Set.Ioc (0:ℝ) (1/10) →
      let d := geomMetric b m α γ
      ENNReal.ofReal (c*(infoWorkload d γ*Real.log (1/δ))) ≤ Cstar d γ δ ∧
      Cstar d γ δ ≤ Bstar d γ δ ∧
      Bstar d γ δ ≤ ENNReal.ofReal (C*(infoWorkload d γ*Real.log (1/δ))) := by
  obtain ⟨p,Q,hp,hQ,Hoff⟩ := phase_offcritical_workloads b hb α hα hne
  obtain ⟨K,_,hK,_,HD,_⟩ := theorem_D
  refine ⟨1/8,K*Q,by norm_num,mul_pos hK hQ,?_⟩
  intro m hm γ δ hγ hδ d
  letI : Nonempty (Fin m → Fin b) := ⟨fun _ => ⟨0,by omega⟩⟩
  have hd := phase_geom_pseudometric_recovered b m hb α γ hα.le hγ.1.le
  have d0 (i j : Fin m → Fin b) : 0 ≤ d i j := by
    have H := hd.2.2 i j i
    rw [hd.1 i,hd.2.1 j i] at H
    change 0 ≤ d i j
    nlinarith only [H]
  have hδ' : δ ∈ Set.Ioc (0:ℝ) (1/4) := ⟨hδ.1,by linarith [hδ.2]⟩
  have hh := phase_adaptive_info_lower_recovered d hd d0 γ δ hγ hδ'
  have hF := (Hoff m hm γ hγ).2
  have hlog : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ.1).mpr (by linarith [hδ.2]))
  refine ⟨?_,phase_adaptive_cost_order_recovered d γ δ,?_⟩
  · rw [show (1/8:ℝ)*(infoWorkload d γ*Real.log (1/δ)) =
          infoWorkload d γ*Real.log (1/δ)/8 by ring]
    exact hh
  · exact (HD d hd γ δ hγ hδ').2.2.trans (ENNReal.ofReal_le_ofReal (by
      have X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hK.le) hlog
      rw [show K*Q*(infoWorkload d γ*Real.log (1/δ)) =
          K*(Q*infoWorkload d γ)*Real.log (1/δ) by ring]
      exact X))



end MetricMinTest.Supplement

end

section

open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem phase_first_recovered :
(∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
        (α < 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ)))) ∧
        (α = 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ)))) ∧
        (1 / 2 < α →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ)))) ∧
        infoWorkload (geomMetric b m α γ) γ = (b : ℝ) ^ m /
          (γ ^ 2 * (1 + (1 - 1 / (b : ℝ)) *
            ∑ t ∈ Finset.Icc 1 m, (b : ℝ) ^ ((1 - 2 * α) * (t : ℝ)))) ∧
        certWorkload (geomMetric b m α γ) γ =
          (if α < 1 / 2 then (γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) else (γ ^ 2)⁻¹ * (b : ℝ) ^ m) ∧
        (α ≠ 1 / 2 →
          ENNReal.ofReal (c * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cstar (geomMetric b m α γ) γ δ ∧
          Cstar (geomMetric b m α γ) γ δ ≤ Bstar (geomMetric b m α γ) γ δ ∧
          Bstar (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))))) := by
  intro b hb α hα
  have sub : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ,
      γ ∈ Set.Ioc (0:ℝ) (1/4) → δ ∈ Set.Ioc (0:ℝ) (1/10) → α < 1/2 →
      ENNReal.ofReal (c*((γ^2)⁻¹*((b:ℝ)^m)^(2*α)*Real.log (1/δ))) ≤
        Cna (geomMetric b m α γ) γ δ := by
    by_cases h : α < 1/2
    · obtain ⟨c,hc,H⟩ := phase_sub_lower_recovered b hb α hα h
      exact ⟨c,hc,fun m hm γ δ hγ hδ _ => H m hm γ δ hγ hδ⟩
    · exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ hx => (h hx).elim⟩
  have super : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ,
      γ ∈ Set.Ioc (0:ℝ) (1/4) → δ ∈ Set.Ioc (0:ℝ) (1/10) → 1/2 < α →
      ENNReal.ofReal (c*((γ^2)⁻¹*(b:ℝ)^m*Real.log ((b:ℝ)^m/δ))) ≤
        Cna (geomMetric b m α γ) γ δ := by
    by_cases h : 1/2 < α
    · obtain ⟨c,hc,H⟩ := phase_super_lower_recovered b hb α h
      exact ⟨c,hc,fun m hm γ δ hγ hδ _ => H m hm γ δ hγ hδ⟩
    · exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ hx => (h hx).elim⟩
  have adap : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ,
      γ ∈ Set.Ioc (0:ℝ) (1/4) → δ ∈ Set.Ioc (0:ℝ) (1/10) → α ≠ 1/2 →
      let d := geomMetric b m α γ
      ENNReal.ofReal (c*(infoWorkload d γ*Real.log (1/δ))) ≤ Cstar d γ δ ∧
        Cstar d γ δ ≤ Bstar d γ δ ∧
        Bstar d γ δ ≤ ENNReal.ofReal (C*(infoWorkload d γ*Real.log (1/δ))) := by
    by_cases h : α = 1/2
    · exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ _ _ _ _ hn => (hn h).elim⟩
    · obtain ⟨c,C,hc,hC,H⟩ := phase_adaptive_offcritical_recovered b hb α hα h
      exact ⟨c,C,hc,hC,fun m hm γ δ hγ hδ _ => H m hm γ δ hγ hδ⟩
  obtain ⟨cs,hcs,S⟩ := sub
  obtain ⟨cp,hcp,P⟩ := super
  obtain ⟨ck,Ck,hck,hCk,K⟩ := theorem_4_9.2 b hb
  obtain ⟨ca,Ca,hca,hCa,A⟩ := adap
  let c := min (min cs cp) (min ck ca)
  let C := max 33 (max Ck Ca)
  have hc : 0 < c := lt_min (lt_min hcs hcp) (lt_min hck hca)
  have hC : 0 < C := (by norm_num : (0:ℝ)<33).trans_le (le_max_left _ _)
  have hS : c ≤ cs := (min_le_left _ _).trans (min_le_left _ _)
  have hP : c ≤ cp := (min_le_left _ _).trans (min_le_right _ _)
  have hK : c ≤ ck := (min_le_right _ _).trans (min_le_left _ _)
  have hA : c ≤ ca := (min_le_right _ _).trans (min_le_right _ _)
  have h33 : (33:ℝ) ≤ C := le_max_left _ _
  have hKC : Ck ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : Ca ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro m hm γ δ hγ hδ
  let d := geomMetric b m α γ
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hk : (1:ℝ) ≤ (b:ℝ)^m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hL : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hLk : 0 ≤ Real.log ((b:ℝ)^m/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hHi : 0 ≤ infoWorkload d γ := (phase_geom_info_pos b m hb hm α γ hα hγ.1).le
  have e := phase_expected_le_hard_recovered d γ δ
  have weaken (x l u : ℝ) (hx : 0 ≤ x) (hl : c ≤ l) (hu : u ≤ C) (A B : ℝ≥0∞)
      (hm1 : ENNReal.ofReal (l*x) ≤ A) (hm2 : A ≤ B) (hm3 : B ≤ ENNReal.ofReal (u*x)) :
      ENNReal.ofReal (c*x) ≤ A ∧ A ≤ B ∧ B ≤ ENNReal.ofReal (C*x) :=
    ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl hx)).trans hm1,
      hm2,hm3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu hx))⟩
  refine ⟨?_,?_,?_,?_,phase_geom_cert_formula b m hb hm α γ hα hγ.1,?_⟩
  · intro h
    exact weaken _ _ _ (by positivity) hS h33 _ _ (S m hm γ δ hγ hδ h) e
      (phase_one_center_upper_recovered b m hb α γ δ hα hγ hδ)
  · intro h
    subst α
    have H := K m hm γ δ hγ hδ
    have X := phase_geom_cert_formula b m hb hm (1/2) γ (by norm_num) hγ.1
    rw [if_neg (by norm_num : ¬ (1/2:ℝ) < 1/2)] at X
    rw [X] at H
    exact weaken _ _ _ (by positivity) hK hKC _ _ H.1 H.2.1 H.2.2.1
  · intro h
    exact weaken _ _ _ (by positivity) hP h33 _ _ (P m hm γ δ hγ hδ h) e
      (phase_all_centers_upper_recovered b m hb α γ δ hγ hδ)
  · simpa only [one_div] using phase_geom_info_formula b m hb hm α γ hα hγ.1
  · intro h
    obtain ⟨aa,bb,cc⟩ := A m hm γ δ hγ hδ h
    exact weaken _ _ _ (mul_nonneg hHi hL) hA hAC _ _ aa bb cc



end MetricMinTest.Supplement

end

section

open scoped ENNReal
namespace MetricMinTest.Supplement

theorem phase_tradeoff_sandwich_recovered (lowerN upperN lowerA upperA : ℝ)
    (hLn : 0 < lowerN) (hLa : 0 < lowerA) (hUa : 0 < upperA) (hUn : 0 < upperN)
    (x y k p q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hp : 0 < p) (hq : 0 < q)
    (hlo : p*k*y ≤ x) (hhi : x ≤ q*k*y)
    (A N : ℝ≥0∞)
    (ahn : ENNReal.ofReal (lowerA*y) ≤ A) (ahp : A ≤ ENNReal.ofReal (upperA*y))
    (nhn : ENNReal.ofReal (lowerN*x) ≤ N) (nhp : N ≤ ENNReal.ofReal (upperN*x)) :
    ENNReal.ofReal ((lowerN*p/upperA)*k)*A ≤ N ∧
    N ≤ ENNReal.ofReal ((upperN*q/lowerA)*k)*A := by
  let c := lowerN*p/upperA*k
  let C := upperN*q/lowerA*k
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ENNReal.ofReal c*A ≤ N ∧ N ≤ ENNReal.ofReal C*A
  constructor
  · calc
      _ ≤ ENNReal.ofReal c*ENNReal.ofReal (upperA*y) := by gcongr
      _ = ENNReal.ofReal (lowerN*(p*k*y)) := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        dsimp [c]
        field_simp [hUa.ne'] <;> ring
      _ ≤ ENNReal.ofReal (lowerN*x) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlo hLn.le)
      _ ≤ _ := nhn
  · calc
      _ ≤ ENNReal.ofReal (upperN*x) := nhp
      _ ≤ ENNReal.ofReal (upperN*(q*k*y)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hhi hUn.le)
      _ = ENNReal.ofReal C*ENNReal.ofReal (lowerA*y) := by
        rw [← ENNReal.ofReal_mul hC]
        congr 1
        dsimp [C]
        field_simp [hLa.ne'] <;> ring
      _ ≤ _ := by gcongr

theorem phase_ratio_super_fixed_recovered (b k F H L p q : ℝ)
    (hb : 1 < b) (hbk : b ≤ k) (hH : 0 ≤ H) (hL : 0 < L)
    (hp : 0 < p) (hq : 0 < q) (hl : p*H ≤ F) (hu : F ≤ q*H) :
    (p/L)*Real.log k*(H*L) ≤ F*(Real.log k+L) ∧
    F*(Real.log k+L) ≤ (q*(L⁻¹ + (Real.log b)⁻¹))*Real.log k*(H*L) := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hlogs := Real.log_le_log hb₀ hbk
  have hk : 0 ≤ Real.log k := hlog.le.trans hlogs
  have hF : 0 ≤ F := (mul_nonneg hp.le hH).trans hl
  constructor
  · calc
      _ = (p*H)*Real.log k := by field_simp [hL.ne'] <;> ring
      _ ≤ F*Real.log k := mul_le_mul_of_nonneg_right hl hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL.le) hF
  · have E : 1 ≤ (Real.log b)⁻¹*Real.log k :=
      (le_inv_mul_iff₀ hlog).mpr (by simpa using hlogs)
    calc
      _ ≤ (q*H)*(Real.log k+L) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ (q*H)*(Real.log k+L*((Real.log b)⁻¹*Real.log k)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hq.le hH)
        exact add_le_add_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left E hL.le) _
      _ = _ := by field_simp [hL.ne',hlog.ne'] <;> ring



end MetricMinTest.Supplement

end

section

open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem phase_consequence_recovered :
(∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → ∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        (α < 1 / 2 →
          ENNReal.ofReal c * Cstar (geomMetric b m α γ) γ δ ≤ Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ ENNReal.ofReal C * Cstar (geomMetric b m α γ) γ δ ∧
          ENNReal.ofReal c * Bstar (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤ ENNReal.ofReal C * Bstar (geomMetric b m α γ) γ δ) ∧
        (1 / 2 < α →
          ENNReal.ofReal (c * Real.log ((b : ℝ) ^ m)) * Cstar (geomMetric b m α γ) γ δ ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * Real.log ((b : ℝ) ^ m)) * Cstar (geomMetric b m α γ) γ δ ∧
          ENNReal.ofReal (c * Real.log ((b : ℝ) ^ m)) * Bstar (geomMetric b m α γ) γ δ ≤
            Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * Real.log ((b : ℝ) ^ m)) * Bstar (geomMetric b m α γ) γ δ)) := by
  intro b hb α hα δ hδ
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : (0:ℝ) < b := zero_lt_one.trans hb'
  let L := Real.log (1/δ)
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hδ.1).mpr (by linarith [hδ.2]))
  obtain ⟨c,C,hc,hC,H⟩ := phase_first_recovered b hb α hα
  rcases lt_trichotomy α (1/2) with h | h | h
  · obtain ⟨p,q,hp,hq,Hf⟩ := phase_offcritical_workloads b hb α hα h.ne
    refine ⟨c*p/C,C*q/c,by positivity,by positivity,?_⟩
    intro m hm γ hγ
    let d := geomMetric b m α γ
    let X := certWorkload d γ*L
    let Y := infoWorkload d γ*L
    have hy : 0 ≤ Y := mul_nonneg (phase_geom_info_pos b m hb hm α γ hα hγ.1).le hL.le
    have R := Hf m hm γ hγ
    have hlo : p*1*Y ≤ X := by
      simpa only [one_mul,mul_one,mul_assoc] using mul_le_mul_of_nonneg_right R.1 hL.le
    have hhi : X ≤ q*1*Y := by
      simpa only [one_mul,mul_one,mul_assoc] using mul_le_mul_of_nonneg_right R.2 hL.le
    have hx : 0 ≤ X := (mul_nonneg (mul_nonneg hp.le zero_le_one) hy).trans hlo
    obtain ⟨S,_,_,_,F,A⟩ := H m hm γ δ hγ hδ
    rw [if_pos h] at F
    have SN := S h
    rw [← F] at SN
    obtain ⟨an,ao,ap⟩ := A h.ne
    have EC := phase_tradeoff_sandwich_recovered c C c C hc hc hC hC X Y 1 p q hx hy
      zero_le_one hp hq hlo hhi (Cstar d γ δ) (Cna d γ δ) an (ao.trans ap) SN.1 (SN.2.1.trans SN.2.2)
    have EB := phase_tradeoff_sandwich_recovered c C c C hc hc hC hC X Y 1 p q hx hy
      zero_le_one hp hq hlo hhi (Bstar d γ δ) (Bna d γ δ) (an.trans ao) ap (SN.1.trans SN.2.1) SN.2.2
    refine ⟨fun _ => ?_,fun hn => (lt_asymm h hn).elim⟩
    simpa only [mul_one] using And.intro EC.1 (And.intro EC.2 (And.intro EB.1 EB.2))
  · subst α
    exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ _ _ =>
      ⟨fun hn => (lt_irrefl _ hn).elim,fun hn => (lt_irrefl _ hn).elim⟩⟩
  · obtain ⟨p,q,hp,hq,Hf⟩ := phase_offcritical_workloads b hb α hα h.ne'
    let P := p/L
    let Q := q*(L⁻¹+(Real.log (b:ℝ))⁻¹)
    have hp' : 0 < P := div_pos hp hL
    have hq' : 0 < Q := by dsimp [Q]; positivity
    refine ⟨c*P/C,C*Q/c,by positivity,by positivity,?_⟩
    intro m hm γ hγ
    let d := geomMetric b m α γ
    let k := (b:ℝ)^m
    let X := certWorkload d γ*Real.log (k/δ)
    let Y := infoWorkload d γ*L
    have hI : 0 ≤ infoWorkload d γ := (phase_geom_info_pos b m hb hm α γ hα hγ.1).le
    have hy : 0 ≤ Y := mul_nonneg hI hL.le
    have hk : 0 < k := pow_pos hb₀ _
    have hbk : (b:ℝ) ≤ k := by
      change (b:ℝ) ≤ (b:ℝ)^m
      simpa only [pow_one] using pow_le_pow_right₀ hb'.le hm
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg (hb'.le.trans hbk)
    have logE : Real.log (k/δ) = Real.log k+L := by
      dsimp [L]
      rw [Real.log_div hk.ne' hδ.1.ne',Real.log_div one_ne_zero hδ.1.ne',Real.log_one]
      ring
    obtain ⟨l,u⟩ := Hf m hm γ hγ
    have R := phase_ratio_super_fixed_recovered b k (certWorkload d γ) (infoWorkload d γ)
      L p q hb' hbk hI hL hp hq l u
    have hlo : P*Real.log k*Y ≤ X := by dsimp only [X]; rw [logE]; exact R.1
    have hhi : X ≤ Q*Real.log k*Y := by dsimp only [X]; rw [logE]; exact R.2
    have hx : 0 ≤ X := (mul_nonneg (mul_nonneg hp'.le hlogk) hy).trans hlo
    obtain ⟨_,_,S,_,F,A⟩ := H m hm γ δ hγ hδ
    rw [if_neg h.not_gt] at F
    have SN := S h
    rw [← F] at SN
    obtain ⟨an,ao,ap⟩ := A h.ne'
    have EC := phase_tradeoff_sandwich_recovered c C c C hc hc hC hC X Y (Real.log k) P Q hx hy
      hlogk hp' hq' hlo hhi (Cstar d γ δ) (Cna d γ δ) an (ao.trans ap) SN.1 (SN.2.1.trans SN.2.2)
    have EB := phase_tradeoff_sandwich_recovered c C c C hc hc hC hC X Y (Real.log k) P Q hx hy
      hlogk hp' hq' hlo hhi (Bstar d γ δ) (Bna d γ δ) (an.trans ao) ap (SN.1.trans SN.2.1) SN.2.2
    exact ⟨fun hn => (lt_asymm h hn).elim,fun _ => ⟨EC.1,EC.2,EB.1,EB.2⟩⟩



end MetricMinTest.Supplement

end

section

open MetricMinTest MetricMinTest.Supplement
open scoped ENNReal BigOperators
theorem solution :
    (∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
        (α < 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ)))) ∧
        (α = 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ)))) ∧
        (1 / 2 < α →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ)))) ∧
        infoWorkload (geomMetric b m α γ) γ = (b : ℝ) ^ m /
          (γ ^ 2 * (1 + (1 - 1 / (b : ℝ)) *
            ∑ t ∈ Finset.Icc 1 m, (b : ℝ) ^ ((1 - 2 * α) * (t : ℝ)))) ∧
        certWorkload (geomMetric b m α γ) γ =
          (if α < 1 / 2 then (γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) else (γ ^ 2)⁻¹ * (b : ℝ) ^ m) ∧
        (α ≠ 1 / 2 →
          ENNReal.ofReal (c * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cstar (geomMetric b m α γ) γ δ ∧
          Cstar (geomMetric b m α γ) γ δ ≤ Bstar (geomMetric b m α γ) γ δ ∧
          Bstar (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))))) ∧
    (∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → ∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        (α < 1 / 2 →
          ENNReal.ofReal c * Cstar (geomMetric b m α γ) γ δ ≤ Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ ENNReal.ofReal C * Cstar (geomMetric b m α γ) γ δ ∧
          ENNReal.ofReal c * Bstar (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤ ENNReal.ofReal C * Bstar (geomMetric b m α γ) γ δ) ∧
        (1 / 2 < α →
          ENNReal.ofReal (c * Real.log ((b : ℝ) ^ m)) * Cstar (geomMetric b m α γ) γ δ ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * Real.log ((b : ℝ) ^ m)) * Cstar (geomMetric b m α γ) γ δ ∧
          ENNReal.ofReal (c * Real.log ((b : ℝ) ^ m)) * Bstar (geomMetric b m α γ) γ δ ≤
            Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * Real.log ((b : ℝ) ^ m)) * Bstar (geomMetric b m α γ) γ δ)) := by
  exact ⟨phase_first_recovered,phase_consequence_recovered⟩

end

#print axioms solution
