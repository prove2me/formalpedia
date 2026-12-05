-- Prove2me | solution 1 for Kyprianou.Ch07.firstMomentPreservingPositiveTailCollapseMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T09:57:29.259617+00:00
-- url     : https://prove2.me/submissions/5dd03b68-e0ed-4e1d-a634-550d28eaba22

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false


theorem solution (Pi : Measure ℝ) (Kp Kn : NNReal) (e : ℝ)
    (he : 0 < e) (he1 : e ≤ 1) (hPi : IsLevyMeasure Pi)
    (hPositive : (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) = ⊤) :
    let core := Pi.restrict (Icc (-1) e) + (Kn:ENNReal) • Measure.dirac (-1)
    let tail := Pi.restrict (Ioc e 1) + (Kp:ENNReal) • Measure.dirac 1
    let m := (∫⁻ z in Ioc e 1, ENNReal.ofReal z ∂Pi) + (Kp:ENNReal)
    let atom := (m / ENNReal.ofReal e) • Measure.dirac e
    let nu := core + atom
    (Pi.restrict (Icc (-1) 1) + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1) = core + tail) ∧
    IsLevyMeasure core ∧ IsLevyMeasure nu ∧
    core (Icc (-1) 1)ᶜ = 0 ∧ nu (Icc (-1) 1)ᶜ = 0 ∧
    tail univ < ⊤ ∧ atom univ < ⊤ ∧ m < ⊤ ∧
    Integrable (fun z : ℝ => z) tail ∧ Integrable (fun z : ℝ => z) atom ∧
    (∫ z,z ∂tail) = (∫ z,z ∂atom) ∧
    nu.restrict (Ioc 0 1) = Pi.restrict (Ioc 0 e) + atom ∧
    nu.restrict (Ico (-1) 0) = Pi.restrict (Ico (-1) 0) + (Kn:ENNReal) • Measure.dirac (-1) ∧
    ¬ ((∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂nu) < ⊤) := by
  classical
  let S := Icc (-1:ℝ) e
  let T := Ioc e (1:ℝ)
  let m₀ := ∫⁻ z in T, ENNReal.ofReal z ∂Pi
  let m := m₀ + (Kp:ENNReal)
  let r := m / ENNReal.ofReal e
  let N := (Kn:ENNReal) • Measure.dirac (-1:ℝ)
  let P := (Kp:ENNReal) • Measure.dirac (1:ℝ)
  let M := r • Measure.dirac e
  let core := Pi.restrict S + N
  let tail := Pi.restrict T + P
  let nu := core + M
  have hTail : Pi T < ⊤ := by
    have hle : ENNReal.ofReal (e^2) * Pi T ≤ ∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂Pi := by
      calc
        _ = ∫⁻ _z in T, ENNReal.ofReal (e^2) ∂Pi := by simp [mul_comm]
        _ ≤ ∫⁻ z in T, ENNReal.ofReal (min 1 (z^2)) ∂Pi := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioc : MeasurableSet T)] with z hz
          exact ENNReal.ofReal_le_ofReal (le_min (by nlinarith) (by nlinarith [hz.1,hz.2]))
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    by_contra! hh
    rw [top_le_iff.mp hh, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos he)).ne'] at hle
    exact (not_lt_of_ge hle) hPi.2
  have hfin : tail univ < ⊤ := by
    change (Pi.restrict T + P) univ < ⊤
    simp only [Measure.add_apply, Measure.restrict_apply_univ, P, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨hTail,ENNReal.coe_lt_top⟩
  letI : IsFiniteMeasure (Pi.restrict T) := ⟨by simpa only [Measure.restrict_apply_univ] using hTail⟩
  letI : IsFiniteMeasure tail := ⟨hfin⟩
  have hI₀ : Integrable (fun z : ℝ => z) (Pi.restrict T) := by
    apply Integrable.of_bound (C := 1) (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioc : MeasurableSet T)] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (he.le.trans hz.1.le)]
    exact hz.2
  have hM₀ : m₀ < ⊤ := by
    apply lt_of_le_of_lt _ hTail
    calc
      m₀ ≤ ∫⁻ _z in T, (1:ENNReal) ∂Pi := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioc : MeasurableSet T)] with z hz
        exact ENNReal.ofReal_le_one.mpr hz.2
      _ = Pi T := by simp
  have hm : m < ⊤ := ENNReal.add_lt_top.mpr ⟨hM₀,ENNReal.coe_lt_top⟩
  have hr : r < ⊤ := ENNReal.div_lt_top hm.ne (ENNReal.ofReal_pos.mpr he).ne'
  have hMf : M univ < ⊤ := by simpa [M,Measure.smul_apply,smul_eq_mul] using hr
  have hDirac (a : ℝ) (k : ENNReal) (hk : k ≠ ⊤) :
      Integrable (fun z : ℝ => z) (k • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure hk
  have hItail : Integrable (fun z : ℝ => z) tail := hI₀.add_measure (hDirac 1 _ ENNReal.coe_ne_top)
  have hIM : Integrable (fun z : ℝ => z) M := hDirac e r hr.ne
  have hME : ∫ z,z ∂M = m.toReal := by
    rw [show M = r • Measure.dirac e by rfl,integral_smul_measure,integral_dirac]
    simp only [r,ENNReal.toReal_div,ENNReal.toReal_ofReal he.le,smul_eq_mul]
    field_simp
  have hTE : ∫ z,z ∂tail = m.toReal := by
    have hNN : 0 ≤ᵐ[Pi.restrict T] fun z : ℝ => z :=
      (ae_restrict_mem (show MeasurableSet T from measurableSet_Ioc)).mono fun z hz => he.le.trans hz.1.le
    have hE := ofReal_integral_eq_lintegral_ofReal hI₀ hNN
    have hNN' := integral_nonneg_of_ae hNN
    have hE' : ∫ z,z ∂Pi.restrict T = m₀.toReal := by
      have hh := congrArg ENNReal.toReal hE
      rwa [ENNReal.toReal_ofReal hNN'] at hh
    rw [show tail = Pi.restrict T + P by rfl,
      integral_add_measure hI₀ (hDirac 1 _ ENNReal.coe_ne_top),hE']
    change m₀.toReal + (∫ z : ℝ,z ∂(Kp:ENNReal) • Measure.dirac 1) = (m₀+(Kp:ENNReal)).toReal
    rw [integral_smul_measure, integral_dirac,ENNReal.toReal_add hM₀.ne ENNReal.coe_ne_top]
    simp [smul_eq_mul]
  have hSplit : Pi.restrict (Icc (-1:ℝ) 1) = Pi.restrict S + Pi.restrict T := by
    rw [← Measure.restrict_union (disjoint_left.mpr fun z hz₁ hz₂ => not_lt_of_ge hz₁.2 hz₂.1)
      (show MeasurableSet T from measurableSet_Ioc)]
    congr 1
    ext z
    change (-1 ≤ z ∧ z ≤ 1) ↔ (-1 ≤ z ∧ z ≤ e) ∨ (e < z ∧ z ≤ 1)
    constructor
    · intro hz
      rcases le_or_gt z e with h | h
      · exact Or.inl ⟨hz.1,h⟩
      · exact Or.inr ⟨h,hz.2⟩
    · rintro (⟨hl,hu⟩ | ⟨hl,hu⟩)
      · exact ⟨hl,hu.trans he1⟩
      · exact ⟨by linarith,hu⟩
  have hLC : IsLevyMeasure core := by
    constructor
    · have hh := (Measure.restrict_le_self (μ := Pi) (s := S) ({0} : Set ℝ)).trans_eq hPi.1
      have hh' : Pi.restrict S {0} = 0 := le_antisymm hh bot_le
      simp [core,N,hh']
    · have hh := (lintegral_mono' (Measure.restrict_le_self (μ := Pi) (s := S)) (le_refl
        (fun z : ℝ => ENNReal.ofReal (min 1 (z^2))))).trans_lt hPi.2
      rw [show core = Pi.restrict S + N by rfl,lintegral_add_measure,show N = (Kn:ENNReal) • Measure.dirac (-1:ℝ) by rfl,lintegral_smul_measure,lintegral_dirac]
      exact ENNReal.add_lt_top.mpr ⟨hh,ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩
  have hLN : IsLevyMeasure nu := by
    constructor
    · simp [nu,M,hLC.1,Measure.smul_apply,ne_of_gt he, Ne.symm (ne_of_gt he)]
    · rw [show nu = core + M by rfl,lintegral_add_measure,show M = r • Measure.dirac e by rfl,lintegral_smul_measure,lintegral_dirac]
      exact ENNReal.add_lt_top.mpr ⟨hLC.2,ENNReal.mul_lt_top hr ENNReal.ofReal_lt_top⟩
  have hSC : core (Icc (-1:ℝ) 1)ᶜ = 0 := by
    have hS₁ : S ⊆ Icc (-1:ℝ) 1 := fun _ hz => ⟨hz.1,hz.2.trans he1⟩
    have hE : (Icc (-1:ℝ) 1)ᶜ ∩ S = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz => hz.1 (hS₁ hz.2)
    simp [core,N,Measure.restrict_apply measurableSet_Icc.compl,hE,Measure.smul_apply]
  have hSN : nu (Icc (-1:ℝ) 1)ᶜ = 0 := by
    have heS : e ∈ Icc (-1:ℝ) 1 := ⟨by linarith,he1⟩
    simp [nu,M,hSC,Measure.smul_apply,heS]
  have hRp : nu.restrict (Ioc 0 1) = Pi.restrict (Ioc 0 e) + M := by
    have hE : Ioc (0:ℝ) 1 ∩ S = Ioc 0 e := by
      ext z
      simp only [mem_inter_iff,mem_Ioc,mem_Icc,S]
      constructor
      · exact fun hz => ⟨hz.1.1,hz.2.2⟩
      · exact fun hz => ⟨⟨hz.1,hz.2.trans he1⟩,⟨by linarith [hz.1],hz.2⟩⟩
    simp [nu,core,N,M,Measure.restrict_add,Measure.restrict_smul,
      Measure.restrict_restrict measurableSet_Ioc,hE,restrict_dirac,he,he1,show ¬ (1:ℝ) < 0 by norm_num]
  have hRn : nu.restrict (Ico (-1) 0) = Pi.restrict (Ico (-1) 0) + N := by
    have hE : Ico (-1:ℝ) 0 ∩ S = Ico (-1) 0 :=
      inter_eq_left.mpr fun _ hz => ⟨hz.1,hz.2.le.trans he.le⟩
    simp [nu,core,N,M,Measure.restrict_add,Measure.restrict_smul,
      Measure.restrict_restrict measurableSet_Ico,hE,restrict_dirac,not_lt_of_ge he.le]
  have hVar : ¬ ((∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂nu) < ⊤) := by
    intro h
    let B := {z : ℝ | |z| < 1}
    have hB : B ⊆ Icc (-1:ℝ) 1 := fun z hz => by
      have hh := abs_lt.mp (show |z| < 1 from hz)
      exact ⟨hh.1.le,hh.2.le⟩
    have hc : Pi.restrict S ≤ nu :=
      (Measure.le_add_right (le_refl (Pi.restrict S)) : Pi.restrict S ≤ core).trans
        (Measure.le_add_right (le_refl core))
    have hb : Pi.restrict B ≤ nu.restrict B + Pi.restrict T := by
      have hu : Pi.restrict (Icc (-1:ℝ) 1) ≤ nu + Pi.restrict T := by
        rw [hSplit]
        exact add_le_add_left hc _
      have hh := Measure.restrict_mono (s := B) subset_rfl hu
      rw [Measure.restrict_restrict_of_subset hB,Measure.restrict_add] at hh
      exact hh.trans (add_le_add_right Measure.restrict_le_self _)
    have hTAbs : (∫⁻ z, ENNReal.ofReal |z| ∂Pi.restrict T) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z : ℝ => abs_nonneg z)).1 hI₀.abs.hasFiniteIntegral
    have hsmall : (∫⁻ z in B, ENNReal.ofReal |z| ∂Pi) < ⊤ := by
      apply (lintegral_mono' hb le_rfl).trans_lt
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨h,hTAbs⟩
    have hpos : (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) < ⊤ := by
      have he' : Ioc (0:ℝ) 1 ⊆ B ∪ {(1:ℝ)} := by
        intro z hz
        rcases lt_or_eq_of_le hz.2 with hlt | heq
        · exact Or.inl (by simpa [B,abs_of_pos hz.1] using hlt)
        · exact Or.inr heq
      have hOne : Pi {(1:ℝ)} < ⊤ := by
        apply lt_of_le_of_lt _ hPi.2
        calc
          Pi {(1:ℝ)} = ∫⁻ z in {(1:ℝ)}, ENNReal.ofReal (min 1 (z^2)) ∂Pi := by simp
          _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
      have hR := (Measure.restrict_mono he' (le_refl Pi)).trans
        (Measure.restrict_union_le B {(1:ℝ)})
      apply (lintegral_mono' hR (fun z => ENNReal.ofReal_le_ofReal (le_abs_self z))).trans_lt
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨hsmall, by simpa using hOne⟩
    exact hpos.ne hPositive
  refine ⟨?_,hLC,hLN,hSC,hSN,hfin,hMf,hm,hItail,hIM,hTE.trans hME.symm,hRp,hRn,hVar⟩
  rw [hSplit]
  change Pi.restrict S + Pi.restrict T + P + N = (Pi.restrict S + N) + (Pi.restrict T + P)
  ac_rfl
