-- Prove2me | solution 1 for Kyprianou.Ch06.spitzerMeshIntegralComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:07:36.375504+00:00
-- url     : https://prove2.me/submissions/1fc897cd-51e5-41de-8acf-0a760faa4e19

import Theorems.hex_1d.hex_cb.Thm_Kyprianou_Ch06_spitzerMeshAveragingKernelBounds
import Theorems.hex_a3.hex_34.Thm_Kyprianou_Ch06_spitzerMeshAverageIdentity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Mesh-averaged sign series detect divergence of the reciprocal-time integral. -/
theorem solution (f : Real → ENNReal) (hf : Measurable f) :
    let F (h : Real) := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)
    let I := ∫⁻ t in Ioi (0:Real), ENNReal.ofReal (1/t)*f t ∂volume
    ((∀ M : ENNReal, M<⊤ → ∃ δ : Real, 0<δ ∧ ∀ h : Real, 0<h → h<δ → M≤F h) → I=⊤) ∧
    ((∃ C : ENNReal, C<⊤ ∧ ∃ δ : Real, 0<δ ∧ ∀ h : Real, 0<h → h<δ → F h≤C) → I<⊤) := by
  classical
  let F (h : Real) := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)
  let I := ∫⁻ t in Ioi (0:Real), ENNReal.ofReal (1/t)*f t ∂volume
  let K (a t : Real) := ∑' n : Nat, if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
    then ENNReal.ofReal (1/(n+1:Real)^2) else 0
  have hF : Measurable F := Measurable.ennreal_tsum fun n =>
    measurable_const.mul (hf.comp (measurable_const_mul _))
  have hAvg (a : Real) (ha : 0<a) :
      (∫⁻ h in Icc a (2*a), F h ∂volume) = ∫⁻ t, K a t*f t ∂volume :=
    spitzerMeshAverageIdentity f hf a ha
  have hvol (a : Real) (ha : 0<a) : volume (Icc a (2*a))=ENNReal.ofReal a := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hKn (a t : Real) (ha : 0<a) (ht : t≤0) : K a t=0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    apply if_neg
    intro hn
    have hpos : 0<(n+1:Real)*a := mul_pos (by positivity) ha
    linarith [hn.1]
  have hUpper (a : Real) (ha : 0<a) :
      (∫⁻ h in Icc a (2*a), F h ∂volume) ≤ ENNReal.ofReal (4*a)*I := by
    rw [hAvg a ha]
    change _ ≤ ENNReal.ofReal (4*a)*(∫⁻ t in Ioi (0:Real), ENNReal.ofReal (1/t)*f t ∂volume)
    rw [← lintegral_indicator measurableSet_Ioi]
    have hM : Measurable (fun t : Real => ENNReal.ofReal (1/t)*f t) := ((measurable_const.div measurable_id).ennreal_ofReal.mul hf)
    rw [← lintegral_const_mul _ (hM.indicator measurableSet_Ioi)]
    apply lintegral_mono
    intro t
    dsimp only
    by_cases ht : 0<t
    · rw [Set.indicator_of_mem (show t∈Ioi (0:Real) from ht)]
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0≤4*a)]
      apply mul_le_mul_left
      rw [show 4*a*(1/t)=4*a/t by ring]
      exact (spitzerMeshAveragingKernelBounds a t ha ht).1
    · rw [hKn a t ha (le_of_not_gt ht),zero_mul,Set.indicator_of_notMem (show t∉Ioi (0:Real) from ht),mul_zero]
  have hLower (a : Real) (ha : 0<a) :
      ENNReal.ofReal (a/2)*(∫⁻ t in Ici (2*a), ENNReal.ofReal (1/t)*f t ∂volume) ≤
      ∫⁻ h in Icc a (2*a), F h ∂volume := by
    rw [hAvg a ha,← lintegral_indicator measurableSet_Ici]
    have hM : Measurable (fun t : Real => ENNReal.ofReal (1/t)*f t) := ((measurable_const.div measurable_id).ennreal_ofReal.mul hf)
    rw [← lintegral_const_mul _ (hM.indicator measurableSet_Ici)]
    apply lintegral_mono
    intro t
    dsimp only
    by_cases ht : 2*a≤t
    · rw [Set.indicator_of_mem (show t∈Ici (2*a) from ht),← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0≤a/2)]
      have hp : 0<t := (by positivity : 0<2*a).trans_le ht
      apply mul_le_mul_left
      rw [show a/2*(1/t)=a/(2*t) by ring]
      exact (spitzerMeshAveragingKernelBounds a t ha hp).2 ht
    · rw [Set.indicator_of_notMem (show t∉Ici (2*a) from ht),mul_zero]
      exact bot_le
  constructor
  · intro hd
    by_contra hi
    have hIf : I<⊤ := lt_top_iff_ne_top.mpr hi
    let M := 4*I+1
    have hM : M<⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hIf,ENNReal.one_lt_top⟩
    obtain ⟨δ,hδ,hD⟩ := hd M hM
    let a := δ/4
    have ha : 0<a := by dsimp [a]; positivity
    have hle : ENNReal.ofReal a*M ≤ ∫⁻ h in Icc a (2*a), F h ∂volume := by
      rw [← hvol a ha]
      rw [mul_comm (volume (Icc a (2*a))),← setLIntegral_const]
      apply setLIntegral_mono' measurableSet_Icc
      intro h hh
      exact hD h (ha.trans_le hh.1) (by dsimp [a] at hh; linarith [hh.2])
    have h := hle.trans (hUpper a ha)
    rw [show ENNReal.ofReal (4*a)=ENNReal.ofReal a*4 by rw [show (4:ENNReal)=ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul ha.le]; congr 1 <;> ring, mul_assoc] at h
    have hcancel : M≤4*I := (ENNReal.mul_le_mul_iff_left (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm (ENNReal.ofReal a)] using h)
    have hfinite : 4*I<⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hIf
    exact (not_le_of_gt (ENNReal.lt_add_right hfinite.ne (by norm_num : (1:ENNReal)≠0))) hcancel
  · rintro ⟨C,hC,δ,hδ,hD⟩
    have hTrunc (a : Real) (ha : 0<a) (haδ : 2*a<δ) :
        (∫⁻ t in Ici (2*a), ENNReal.ofReal (1/t)*f t ∂volume) ≤ 2*C := by
      have hle : (∫⁻ h in Icc a (2*a), F h ∂volume) ≤ ENNReal.ofReal a*C := by
        rw [← hvol a ha,mul_comm (volume (Icc a (2*a))),← setLIntegral_const]
        apply setLIntegral_mono' measurableSet_Icc
        intro h hh
        exact hD h (ha.trans_le hh.1) (hh.2.trans_lt haδ)
      have h := (hLower a ha).trans hle
      rw [show ENNReal.ofReal a=ENNReal.ofReal (a/2)*2 by rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by positivity : 0≤a/2)]; congr 1 <;> ring,mul_assoc] at h
      exact (ENNReal.mul_le_mul_iff_left (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0<a/2))) ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm (ENNReal.ofReal (a/2))] using h)
    let A (n : Nat) := Ici (δ/(2*((n:Real)+1)))
    have hA : Monotone A := by
      intro n m hnm t ht
      exact (div_le_div_of_nonneg_left hδ.le (by positivity) (by gcongr)).trans ht
    have hAu : ⋃ n, A n = Ioi (0:Real) := by
      ext t
      constructor
      · intro ht
        obtain ⟨n,hn⟩ := mem_iUnion.mp ht
        exact lt_of_lt_of_le (by positivity : 0<δ/(2*((n:Real)+1))) hn
      · intro ht
        have ht0 : 0<t := ht
        obtain ⟨n,hn⟩ := exists_nat_gt (δ/(2*t))
        refine mem_iUnion.mpr ⟨n,?_⟩
        change δ/(2*((n:Real)+1))≤t
        apply (div_le_iff₀ (by positivity)).mpr
        have he := (div_lt_iff₀ (by positivity : 0<2*t)).mp hn
        nlinarith
    have hI : I≤2*C := by
      change (∫⁻ t in Ioi (0:Real), ENNReal.ofReal (1/t)*f t ∂volume) ≤ _
      let g (n : Nat) := (A n).indicator (fun t : Real => ENNReal.ofReal (1/t)*f t)
      have hg (n : Nat) : Measurable (g n) := (((measurable_const.div measurable_id).ennreal_ofReal.mul hf) : Measurable (fun t : Real => ENNReal.ofReal (1/t)*f t)).indicator measurableSet_Ici
      have hgMono : Monotone g := by
        intro n m hnm t
        by_cases ht : t∈A n
        · rw [show g n t=ENNReal.ofReal (1/t)*f t from Set.indicator_of_mem ht _,show g m t=ENNReal.ofReal (1/t)*f t from Set.indicator_of_mem (hA hnm ht) _]
        · rw [show g n t=0 from Set.indicator_of_notMem ht _]; exact bot_le
      have hgi : (fun t => ⨆ n, g n t) = (Ioi (0:Real)).indicator (fun t => ENNReal.ofReal (1/t)*f t) := by
        funext t
        by_cases ht : t∈Ioi (0:Real)
        · obtain ⟨n,hn⟩ := mem_iUnion.mp (show t∈⋃ n,A n by rwa [hAu])
          rw [Set.indicator_of_mem ht]
          apply le_antisymm
          · apply iSup_le; intro m; exact Set.indicator_le_self' (fun _ _ => bot_le) _
          · exact le_iSup_of_le n (by rw [show g n t=ENNReal.ofReal (1/t)*f t from Set.indicator_of_mem hn _])
        · rw [Set.indicator_of_notMem ht]
          apply le_antisymm _ bot_le
          apply iSup_le
          intro n
          have hn : t∉A n := fun h => ht (by rw [← hAu];exact mem_iUnion.mpr ⟨n,h⟩)
          rw [show g n t=0 from Set.indicator_of_notMem hn _]
          exact bot_le
      rw [← lintegral_indicator measurableSet_Ioi,← hgi,lintegral_iSup hg hgMono]
      apply iSup_le
      intro n
      have ha : 0<δ/(4*((n:Real)+1)) := by positivity
      have haδ : 2*(δ/(4*((n:Real)+1)))<δ := by
        have hn : (1:Real)≤(n:Real)+1 := by linarith [Nat.cast_nonneg (α := Real) n]
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (by positivity : 0<4*((n:Real)+1))).mpr
        nlinarith [mul_pos hδ (show 0<(n:Real)+1 by positivity)]
      have he : 2*(δ/(4*((n:Real)+1)))=δ/(2*((n:Real)+1)) := by
        have hne : (n:Real)+1 ≠ 0 := ne_of_gt (by positivity)
        field_simp
        <;> ring
      rw [show (∫⁻ t, g n t ∂volume) = ∫⁻ t in A n, ENNReal.ofReal (1/t)*f t ∂volume from lintegral_indicator measurableSet_Ici _]
      simpa [A,he] using hTrunc _ ha haδ
    exact hI.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hC)
