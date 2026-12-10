-- Prove2me | solution 1 for Mata2024.Bridges.modelBarrierWidthReserveL1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:42:57.966335+00:00
-- url     : https://prove2.me/submissions/ae3b0ef4-f82f-49f3-a4cb-709bb6a2faa1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_05.hex_77.Thm_Mata2024_Bridges_modelPairCumulativeCashRealSandwich
import Theorems.hex_7e.hex_3f.Thm_Mata2024_Bridges_cumulativeCountSandwichL1
import Theorems.hex_6f.hex_75.Thm_Mata2024_Bridges_realExponentialEpisodeCounts
import Theorems.hex_e3.hex_43.Thm_Mata2024_Bridges_alternatingWidthRenewalContinuity
import Theorems.hex_6b.hex_fc.Thm_Mata2024_Bridges_exponentialUpperEpisodeIndicator
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x b : ℝ) (hq : 0<q) (hb : 0<b)
    (Uall Dall : ℝ→ℕ→Ω→WithTop ℝ≥0)
    (hClocks : ∀ a > 0,
      let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
      let D0 := 1-nu M q a*nuX M q 0 a
      let U := Uall a
      let D := Dall a;
        (∀ n, IsStoppingTime F (U n) ∧ IsStoppingTime F (D n)) ∧ U 0 = firstAbove (lower M x) a ∧
        (∀ n, (∀ ω, U n ω = ⊤ → D n ω = ⊤) ∧ (∀ ω, D n ω = ⊤ → U (n+1) ω = ⊤) ∧
          (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω = (s:WithTop ℝ≥0) →
            let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
            (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
          (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω = (s:WithTop ℝ≥0) →
            let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
            (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) ∧
        Summable (fun n => ∫ ω, disc q (U n ω) ∂P) ∧
        Summable (fun n => ∫ ω, disc q (D n ω) ∂P) ∧
        (∑' n, ∫ ω, disc q (U n ω) ∂P) = nuX M q x a / D0 ∧
        (∑' n, ∫ ω, disc q (D n ω) ∂P) = nuX M q x a * nu M q a / D0 ∧
        (∀ᵐ ω ∂P, (∀ n, U n ω ≤ D n ω ∧ D n ω ≤ U (n+1) ω) ∧
          ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N,
            (t:WithTop ℝ≥0) < U n ω ∧ (t:WithTop ℝ≥0) < D n ω))
    (L R : ℝ→Ω×ℝ→ℝ) (hmL : ∀ a,Measurable (L a)) (hmR : ∀ a,Measurable (R a))
    (hLR : ∀ a > 0, ∀ᵐ ω ∂P, ∀ t,
      L a (ω,t)=(barrier M a x).L t.toNNReal ω ∧ R a (ω,t)=(barrier M a x).R t.toNNReal ω) :
    let S (n : ℕ) : Set (Ω×ℝ) := {z | Uall b n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
      (z.2.toNNReal:WithTop ℝ≥0)<Dall b n z.1}
    let m (z : Ω×ℝ) : ℝ := (⋃ n,S n).indicator 1 z
    let V (a : ℝ) (z : Ω×ℝ) := - L a z + R a z
    Tendsto (fun ε : ℝ => ∫ z, |(V (b+ε) z-V b z)/ε-m z| ∂P.prod (expMeasure q))
      (𝓝[>]0) (𝓝 0) := by
  dsimp only
  let μ := P.prod (expMeasure q)
  let N (E : ℕ→Ω→WithTop ℝ≥0) (z : Ω×ℝ) :=
    ∑' n, @ite ℝ≥0∞ ((E n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
      (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (E n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
  let U a z := (N (Uall a) z).toReal
  let D a z := (N (Dall a) z).toReal
  let S (n : ℕ) : Set (Ω×ℝ) := {z | Uall b n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
    (z.2.toNNReal:WithTop ℝ≥0)<Dall b n z.1}
  let m (z : Ω×ℝ) : ℝ := (⋃ n,S n).indicator 1 z
  let den (a : ℝ) := 1-nu M q a*nuX M q 0 a
  let l (a : ℝ) := nuX M q x a/den a
  let r (a : ℝ) := nuX M q x a*nu M q a/den a
  have hm (T : Ω→WithTop ℝ≥0) (hT : IsStoppingTime F T) :
      Measurable (fun ω => (T ω:ℝ≥0∞)) := hT.measurable.mono hT.measurableSpace_le le_rfl
  have hI (a : ℝ) (ha : 0<a) :
      Integrable (U a) μ ∧ Integrable (D a) μ ∧ (∫ z,U a z ∂μ)=l a ∧ (∫ z,D a z ∂μ)=r a := by
    obtain ⟨hS,_,_,hU,hD,hUl,hDr,_⟩ := hClocks a ha
    have H := Mata2024.Bridges.realExponentialEpisodeCounts P q hq (Uall a)
      (fun n => hm _ (hS n).1) hU
    have J := Mata2024.Bridges.realExponentialEpisodeCounts P q hq (Dall a)
      (fun n => hm _ (hS n).2) hD
    exact ⟨H.2.2.1,J.2.2.1,H.2.2.2.trans hUl,J.2.2.2.trans hDr⟩
  let dL (ε : ℝ) (z : Ω×ℝ) := (L b z-L (b+ε) z)/ε
  let dR (ε : ℝ) (z : Ω×ℝ) := (R b z-R (b+ε) z)/ε
  have hB (ε : ℝ) (he : 0<ε) : ∀ᵐ z ∂μ,U (b+ε) z≤dL ε z ∧ dL ε z≤U b z ∧
      D (b+ε) z≤dR ε z ∧ dR ε z≤D b z := by
    have he' : b<b+ε := lt_add_of_pos_right _ he
    have HB := hClocks b hb
    have HE := hClocks (b+ε) (hb.trans he')
    have H := Mata2024.Bridges.modelPairCumulativeCashRealSandwich M q x b (b+ε) hq hb he'
      (Uall b) (Dall b) (Uall (b+ε)) (Dall (b+ε)) HB.2.1 HE.2.1
      (by
        rintro a A B (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
        · exact HB.2.2.1
        · exact HE.2.2.1)
      HB.2.2.2.2.2.2.2 HE.2.2.2.2.2.2.2 (L b) (R b) (L (b+ε)) (R (b+ε)) (hLR b hb) (hLR _ (hb.trans he'))
    simpa only [add_sub_cancel_left] using H
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>]0, 0<ε := self_mem_nhdsWithin
  have ht := Mata2024.Bridges.alternatingWidthRenewalContinuity M q x b hq hb
  have hTU : Tendsto (fun ε : ℝ => ∫ z,U (b+ε) z ∂μ) (𝓝[>]0) (𝓝 (∫ z,U b z ∂μ)) := by
    rw [(hI b hb).2.2.1]
    exact ht.2.1.congr' (hPos.mono (fun ε he => ((hI _ (add_pos hb he)).2.2.1).symm))
  have hTD : Tendsto (fun ε : ℝ => ∫ z,D (b+ε) z ∂μ) (𝓝[>]0) (𝓝 (∫ z,D b z ∂μ)) := by
    rw [(hI b hb).2.2.2]
    exact ht.2.2.congr' (hPos.mono (fun ε he => ((hI _ (add_pos hb he)).2.2.2).symm))
  have H := Mata2024.Bridges.cumulativeCountSandwichL1 μ (U b) (D b) (hI b hb).1 (hI b hb).2.1
    (fun ε => U (b+ε)) (fun ε => D (b+ε)) dL dR
    (fun ε he => (hI _ (add_pos hb he)).1) (fun ε he => (hI _ (add_pos hb he)).2.1)
    (fun ε _ => (((hmL b).sub (hmL (b+ε))).div_const ε).aestronglyMeasurable)
    (fun ε _ => (((hmR b).sub (hmR (b+ε))).div_const ε).aestronglyMeasurable) hB hTU hTD
  have HB := hClocks b hb
  have hM := (Mata2024.Bridges.exponentialUpperEpisodeIndicator P q hq (Uall b) (Dall b)
    (fun n => hm _ (HB.1 n).1) (fun n => hm _ (HB.1 n).2) HB.2.2.2.2.2.2.2).2.2.2.1
  apply H.congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards [hM] with z hz
  change U b z-D b z=m z at hz
  rw [hz]
  congr 1
  unfold dL dR
  ring
