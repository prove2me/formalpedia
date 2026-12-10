-- Prove2me | solution 1 for Mata2024.corollary4_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:54:21.948189+00:00
-- url     : https://prove2.me/submissions/18d8d3ef-96b3-43bb-b949-f505cf19b3c3

import Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Mathlib
import Mathlib.Order.ConditionallyCompleteLattice.Finset

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem occupationLipschitz {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω×ℝ → ℝ) (hY : Measurable Y) (a b d : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hB : ∀ p,Y p ∈ Icc 0 b) (f g : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (hD : ∀ x ≥ 0, |f x-g x| ≤ d) :
    |(∫ ω, ∫ t in Ici (0:ℝ), Real.exp (-a*t)*f (Y (ω,t)) ∂volume ∂P) -
      (∫ ω, ∫ t in Ici (0:ℝ), Real.exp (-a*t)*g (Y (ω,t)) ∂volume ∂P)| ≤ d/a := by
  let μ := volume.restrict (Ici (0 : ℝ))
  have hE : Integrable (fun t : ℝ => Real.exp (-a*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
  let A (w : ℝ → ℝ) (p : Ω×ℝ) := Real.exp (-a*p.2)*w (Y p)
  have hi (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0)) : Integrable (A w) (P.prod μ) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp_continuousOn (hw.mono (show Icc 0 b ⊆ Ici 0 from fun _ hz => hz.1)))
    have hm : Continuous (fun x : ℝ => w (max 0 x)) :=
      hw.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have hW : Measurable (fun p => w (Y p)) := by
      convert hm.measurable.comp hY using 1
      funext p
      simp [max_eq_right (hB p).1]
    have hmA : Measurable (A w) := ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_snd))).mul hW
    refine ((hE.mul_const C).comp_snd P).mono' hmA.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    unfold A
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (hB p))) (Real.exp_nonneg _)
  have hfI := hi f hf
  have hgI := hi g hg
  change |(∫ ω, ∫ t, A f (ω,t) ∂μ ∂P) - (∫ ω, ∫ t, A g (ω,t) ∂μ ∂P)| ≤ d/a
  rw [← integral_prod (A f) hfI,← integral_prod (A g) hgI,← integral_sub hfI hgI]
  have hId : Integrable (fun p : Ω×ℝ => Real.exp (-a*p.2)*d) (P.prod μ) :=
    (hE.mul_const d).comp_snd P
  have H := norm_integral_le_of_norm_le (f := fun p => A f p-A g p) hId
    (ae_of_all _ fun p => by
      simp only [A,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD _ (hB p).1) (Real.exp_nonneg _))
  rw [Real.norm_eq_abs] at H
  refine H.trans_eq ?_
  rw [integral_prod _ hId]
  change (∫ _ : Ω, ∫ t : ℝ, Real.exp (-a*t)*d ∂μ ∂P) = _
  rw [integral_const,probReal_univ,one_smul,integral_mul_const]
  unfold μ
  rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp [div_eq_mul_inv,mul_comm]

private theorem barrierDifference {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a b x d : ℝ) (ha : 0 < a) (hb : Eligible M b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ x ≥ 0, |f x-g x| ≤ d) :
    |fullOccupation M a x (barrier M b x) f - fullOccupation M a x (barrier M b x) g| ≤ d/a := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let π := barrier M b x
  have hB := (Noba2021.reflection_exists P F N b x hb).1
  obtain ⟨Y,hY,hpath⟩ := Noba2021.Bridges.realReserveMeasurableCadlagVersion N π hB.1 x
  let Z (p : Ω×ℝ) := max 0 (min b (Y p))
  have hZ : Measurable Z := measurable_const.max (measurable_const.min hY)
  have hb₀ : 0 ≤ b := hb.elim (fun h => h.le) (fun h => h.1.symm.le)
  have hZb (p : Ω×ℝ) : Z p ∈ Icc 0 b :=
    ⟨le_max_left _ _,max_le hb₀ (min_le_left _ _)⟩
  have hEq : ∀ᵐ ω ∂P, ∀ t ≥ 0, Z (ω,t) = reserve M x π t.toNNReal ω := by
    filter_upwards [hpath,hB.2] with ω hp hband
    intro t ht
    have H := hband.1 t.toNNReal
    change Noba2021.reserve N x π t.toNNReal ω ∈ Icc 0 b at H
    dsimp [Z]
    rw [hp.1 t ht,min_eq_right H.2,max_eq_right H.1]
    rfl
  have hmatch (u : ℝ → ℝ) :
      fullOccupation M a x π u = ∫ ω, ∫ t in Ici (0:ℝ), Real.exp (-a*t)*u (Z (ω,t)) ∂volume ∂P := by
    unfold fullOccupation occupation
    simp only [WithTop.coe_lt_top,if_true]
    apply integral_congr_ae
    filter_upwards [hEq] with ω ho
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change Real.exp (-a*t)*u (reserve M x π t.toNNReal ω) = Real.exp (-a*t)*u (Z (ω,t))
    rw [ho t ht]
  rw [hmatch f,hmatch g]
  exact occupationLipschitz P Z hZ a b d ha hb₀ hZb f g hf hg hd

private theorem contractFactorBounds {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) :
    0 < K S ∧ K S < 1 := by
  letI : Nonempty E := hS.1.1
  let f : E → ℝ := fun i => exitRate S i / (S.q i + exitRate S i)
  have he (i : E) : 0 < exitRate S i := (hS.1.2.2.1 i).2.2.2.1
  have hq (i : E) : 0 < S.q i := (hS.1.2.2.1 i).2.2.1
  obtain ⟨i,hi⟩ : sSup (Set.range f) ∈ Set.range f :=
    (Set.range_nonempty f).csSup_mem (Set.finite_range f)
  change 0 < sSup (Set.range f) ∧ sSup (Set.range f) < 1
  rw [← hi]
  exact ⟨div_pos (he i) (add_pos (hq i) (he i)),
    (div_lt_one (add_pos (hq i) (he i))).2 (by linarith [hq i])⟩

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  0 < K S ∧ K S < 1 ∧
    ∀ (b : E → ℝ) (f h : ℝ → E → ℝ), Barriers S b → Bspace f → Bspace h →
      supDist f h < ⊤ →
      supDist (Tb S β b f) (Tb S β b h) ≤ ENNReal.ofReal (K S)*supDist f h := by
  classical
  have HK := contractFactorBounds S hS
  refine ⟨HK.1,HK.2,?_⟩
  intro b f h hb hf hh hd
  let d := (supDist f h).toReal
  have hdn : 0 ≤ d := ENNReal.toReal_nonneg
  have HA := Mata2024.hat_properties S hS β hβ
  have hdiff (x : ℝ) (hx : 0 ≤ x) (i : E) :
      |hat S β f x i - hat S β h x i| ≤ d := by
    apply (ENNReal.ofReal_le_iff_le_toReal hd.ne).mp
    calc
      _ = (if 0 ≤ x then ENNReal.ofReal |hat S β f x i - hat S β h x i| else 0) := by simp [hx]
      _ ≤ supDist (hat S β f) (hat S β h) := le_iSup_of_le x
        (le_iSup (fun j : E => if 0 ≤ x then
          ENNReal.ofReal |hat S β f x j - hat S β h x j| else 0) i)
      _ ≤ supDist f h := HA.2 f h hf hh hd
  have hPT (x : ℝ) (i : E) : |Tb S β b f x i-Tb S β b h x i| ≤ K S*d := by
    have H := hS.1.2.2.1 i
    letI : IsProbabilityMeasure (S.Psingle i) := H.1
    have hq : 0 < S.q i := H.2.2.1
    have hr : 0 < exitRate S i := H.2.2.2.1
    have hα : 0 < S.q i + exitRate S i := add_pos hq hr
    let F (z : ℝ) := hat S β f z i
    let G (z : ℝ) := hat S β h z i
    have hi := barrierDifference (S.Psingle i) (S.Fsingle i) (S.single i)
      (S.q i+exitRate S i) (b i) x d hα (hb i) F G
      ((HA.1 f hf i).1) ((HA.1 h hh i).1) (fun z hz => hdiff z hz i)
    unfold Tb barrierValue
    change |v (S.single i) _ β _ _ + exitRate S i * fullOccupation (S.single i) _ _ _ F -
        (v (S.single i) _ β _ _ + exitRate S i * fullOccupation (S.single i) _ _ _ G)| ≤ _
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hr]
    calc
      _ ≤ exitRate S i * (d / (S.q i+exitRate S i)) := mul_le_mul_of_nonneg_left hi hr.le
      _ = (exitRate S i / (S.q i+exitRate S i))*d := by ring
      _ ≤ K S*d := by
        apply mul_le_mul_of_nonneg_right _ hdn
        unfold K
        exact le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩
  unfold supDist
  apply iSup_le
  intro x
  apply iSup_le
  intro i
  by_cases hx : 0 ≤ x
  · simp only [if_pos hx]
    have h := ENNReal.ofReal_le_ofReal (hPT x i)
    rw [ENNReal.ofReal_mul HK.1.le,ENNReal.ofReal_toReal hd.ne] at h
    exact h
  · simp [hx]
