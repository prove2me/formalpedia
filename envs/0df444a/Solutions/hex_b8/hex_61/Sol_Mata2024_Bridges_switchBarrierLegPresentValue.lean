-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierLegPresentValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:09:29.118536+00:00
-- url     : https://prove2.me/submissions/5e309f32-c855-45d5-8990-c2f53739b112

import Theorems.hex_11.hex_a7.Thm_Mata2024_Bridges_switchBarrierMatchesCanonical
import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_14.hex_d5.Thm_Mata2024_Bridges_switchDriverBoundedVariation
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_6a.hex_64.Thm_Mata2024_Bridges_switchDiscountAtSegment
import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Theorems.hex_50.hex_c9.Thm_Mata2024_Bridges_switchDiscountEpochProduct
import Theorems.hex_14.hex_9e.Thm_Mata2024_Bridges_stitchedPolicyMeasure
import Theorems.hex_e2.hex_a3.Thm_Mata2024_Bridges_discountedStitchedMeasure
import Theorems.hex_e1.hex_6d.Thm_Mata2024_Bridges_stieltjesCoordinateLeftLimit
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hπ : IsSwitchBarrier S i b x π) :
    ∀ᵐ ω ∂S.Pmap i,
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let T (n : ℕ) := S.hold n ω
      let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
      let CL (n : ℕ) (z : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s : ℝ)
        else (variationOnFromTo (W n) univ 0 s+W n s)/2+max z 0
      let CR (n : ℕ) (z : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s : ℝ)
        else (variationOnFromTo (W n) univ 0 s-W n s)/2+max (-z) 0
      let l (n : ℕ) (z : ℝ) := leftLim (fun s : ℝ => CL n z s.toNNReal) (T n : ℝ)
      let r (n : ℕ) (z : ℝ) := leftLim (fun s : ℝ => CR n z s.toNNReal) (T n : ℝ)
      let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (T n)+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
      let D (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (J k)*(T k:ℝ))))
      let leg (n : ℕ) (A : ℝ≥0 → ℝ) :=
        ∫⁻ s in Ico (0:ℝ) (T n:ℝ),ENNReal.ofReal (Real.exp (-S.q (J n)*s)) ∂pathMeasure A
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.L u ω)) =
        (∑' n,D n*leg n (CL n (z n))) ∧
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.R u ω)) =
        (∑' n,D n*leg n (CR n (z n))) := by
  have H := hS
  obtain ⟨_,_,_,_,_,_,hSteps,_,hCad,_,_,_,_⟩ := H
  have hVar :
      ∀ᵐ ω ∂S.Pmap i, ∀ n j, BV (S.single j) → LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by
    refine ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => ?_))
    by_cases h : BV (S.single j)
    · exact (Mata2024.Bridges.switchDriverBoundedVariation S hS i j n h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hw => (h hw).elim)
  obtain ⟨a,c,ha,hkBound,hDisc⟩ := Mata2024.Bridges.switchDiscountBound S hS
  filter_upwards [Mata2024.Bridges.switchBarrierMatchesCanonical S hS i x b hb π hπ,
    hVar,hCad i,hSteps i,Mata2024.Bridges.switchEpochBracket S hS i,hπ.1.2.2,hDisc i,
    Mata2024.Bridges.switchDiscountAtSegment S hS i,Mata2024.Bridges.switchDiscountEpochProduct S hS i]
    with ω hForm hV hC hp hE hPol hd hSeg hD
  let τ (n : ℕ) := (epoch S n ω : ℝ)
  let N (t : ℝ) := segmentIndex S t.toNNReal ω
  let J (n : ℕ) := S.state n ω
  let W (n : ℕ) := S.driver (n,J n) ω
  let T (n : ℕ) := S.hold n ω
  let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
  let CL (n : ℕ) (z : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s : ℝ)
    else (variationOnFromTo (W n) univ 0 s+W n s)/2+max z 0
  let CR (n : ℕ) (z : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s : ℝ)
    else (variationOnFromTo (W n) univ 0 s-W n s)/2+max (-z) 0
  let l (n : ℕ) (z : ℝ) := leftLim (fun s : ℝ => CL n z s.toNNReal) (T n : ℝ)
  let r (n : ℕ) (z : ℝ) := leftLim (fun s : ℝ => CR n z s.toNNReal) (T n : ℝ)
  let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (T n)+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
  let D (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (J k)*(T k:ℝ))))
  let leg (n : ℕ) (A : ℝ≥0 → ℝ) :=
    ∫⁻ s in Ico (0:ℝ) (T n:ℝ),ENNReal.ofReal (Real.exp (-S.q (J n)*s)) ∂pathMeasure A
  have hdT (n : ℕ) : τ (n+1)-τ n = (T n:ℝ) := by
    unfold τ T
    rw [epoch,Finset.sum_range_succ,← epoch,NNReal.coe_add,add_sub_cancel_left]
  have hT (n : ℕ) : (0:ℝ) < (T n:ℝ) := by exact_mod_cast (hp.2.1 n).1
  let d₀ (n : ℕ) := τ (n+1)-τ n
  let l₀ (n : ℕ) (u : ℝ) := leftLim (fun s : ℝ => CL n u s.toNNReal) (d₀ n)
  let r₀ (n : ℕ) (u : ℝ) := leftLim (fun s : ℝ => CR n u s.toNNReal) (d₀ n)
  let z₀ : ℕ → ℝ := Nat.rec x (fun n y => y+W n (d₀ n).toNNReal+S.mark (n,J n,J (n+1)) ω-l₀ n y+r₀ n y)
  have heL (n : ℕ) (u : ℝ) : l₀ n u = l n u := by unfold l₀ l d₀; rw [hdT]
  have heR (n : ℕ) (u : ℝ) : r₀ n u = r n u := by unfold r₀ r d₀; rw [hdT]
  have heZ (n : ℕ) : z₀ n = z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change z₀ n+W n (d₀ n).toNNReal+S.mark (n,J n,J (n+1)) ω-l₀ n (z₀ n)+r₀ n (z₀ n) =
        z n+W n (T n)+S.mark (n,J n,J (n+1)) ω-l n (z n)+r n (z n)
      rw [ih,heL,heR,show d₀ n = (T n:ℝ) from hdT n,Real.toNNReal_coe]
  have hForm' (t : ℝ≥0) : let n := segmentIndex S t ω
      π.L t ω = (∑ j ∈ Finset.range n,l j (z j)) + CL n (z n) ((t : ℝ)-τ n).toNNReal ∧
      π.R t ω = (∑ j ∈ Finset.range n,r j (z j)) + CR n (z n) ((t : ℝ)-τ n).toNNReal := by
    have H := hForm t
    let j := segmentIndex S t ω
    change (π.L t ω = (∑ k ∈ Finset.range j,l₀ k (z₀ k))+CL j (z₀ j) ((t:ℝ)-τ j).toNNReal) ∧
      (π.R t ω = (∑ k ∈ Finset.range j,r₀ k (z₀ k))+CR j (z₀ j) ((t:ℝ)-τ j).toNNReal) at H
    simpa only [heZ,heL,heR,j] using H
  have hN (t : ℝ) (ht : 0 ≤ t) : τ (N t) ≤ t ∧ t < τ (N t+1) := by
    have H := (hE.2.2.2.2 t.toNNReal (N t)).mp rfl
    have H₁ : τ (N t) ≤ (t.toNNReal:ℝ) := by exact_mod_cast H.1
    have H₂ : (t.toNNReal:ℝ) < τ (N t+1) := by exact_mod_cast H.2
    simpa only [Real.coe_toNNReal _ ht] using And.intro H₁ H₂
  have hτ : StrictMono τ := fun a b hab => by exact_mod_cast hE.1 hab
  have hτ₀ : τ 0 = 0 := by simp [τ,epoch]
  have hG (n : ℕ) := Mata2024.Bridges.canonicalLegStieltjesPair (W n) (hC n (J n)).1 (hC n (J n)).2
    (b (J n)) (z n) ((hb (J n)).imp id (fun hz => ⟨hz.1,hV n (J n) hz.2⟩))
  choose A R hA hR hLeg _ _ _ _ using hG
  let q (n : ℕ) := S.q (J n)
  let k (t : ℝ) := S.q (S.H t.toNNReal ω)
  let d (t : ℝ) := ENNReal.ofReal (discount S t.toNNReal ω)
  have hk : Measurable k := hd.1
  have hloc : LocallyIntegrable k volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    exact Integrable.of_bound hk.aestronglyMeasurable c (ae_of_all _ fun t => by
      have ht := hkBound (S.H t.toNNReal ω)
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans ht.1)]
      exact ht.2)
  have hmD : Measurable d :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((intervalIntegral.continuous_primitive
        (fun s t => intervalIntegrable_iff.mpr (hloc.integrableOn_isCompact isCompact_uIcc |>.mono_set uIoc_subset_uIcc))
        0).neg.measurable.comp (measurable_coe_nnreal_real.comp measurable_real_toNNReal)))
  have he (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s < τ (n+1)-τ n) :
      d (τ n+s) = D n*ENNReal.ofReal (Real.exp (-q n*s)) := by
    have hsn : s.toNNReal ≤ T n := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hs]
      exact hs'.le.trans_eq (hdT n)
    have htn : (τ n+s).toNNReal = epoch S n ω+s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add,Real.coe_toNNReal _ (add_nonneg (epoch S n ω).coe_nonneg hs),
        Real.coe_toNNReal _ hs]
    unfold d
    rw [htn,hSeg n s.toNNReal hsn,hD n,Real.coe_toNNReal _ hs,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have run (B : ℕ → StieltjesFunction ℝ) (hB : ∀ n t, t < 0 → B n t = 0)
      (F : ℕ → ℝ≥0 → ℝ)
      (hBF : ∀ (n : ℕ) (t : ℝ≥0), B n t = F n t)
      (U : ℝ≥0→ℝ) (hm : Monotone U) (hu : 0 ≤ U 0)
      (hc : ∀ t, ContinuousWithinAt U (Ici t) t)
      (hU : ∀ t : ℝ≥0, U t = (∑ n ∈ Finset.range (N t),
          leftLim (fun s : ℝ => F n s.toNNReal) (T n:ℝ)) + F (N t) ((t:ℝ)-τ (N t)).toNNReal) :
      (∫⁻ t,d t ∂pathMeasure U) = ∑' n,D n * leg n (F n) := by
    have hLf (n : ℕ) := Mata2024.Bridges.stieltjesCoordinateLeftLimit (B n) (F n) (hBF n) _ (hT n)
    have hU₀ (t : ℝ≥0) :
        U t = (∑ n ∈ Finset.range (N t),leftLim (B n) (τ (n+1)-τ n))+B (N t) ((t:ℝ)-τ (N t)) := by
      rw [hU t]
      simp_rw [hLf,hdT]
      have h := hBF (N t) ((t:ℝ)-τ (N t)).toNNReal
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hN t t.coe_nonneg).1)] at h
      rw [h]
    have hMeasure := Mata2024.Bridges.stitchedPolicyMeasure B hB τ hτ hτ₀ N hN U hm hu hc hU₀
    refine (congrArg (fun μ : Measure ℝ => ∫⁻ t,d t ∂μ) hMeasure).trans ?_
    refine (Mata2024.Bridges.discountedStitchedMeasure B hB τ hτ q D d hmD he).trans ?_
    apply tsum_congr
    intro n
    have hM : pathMeasure (F n) = (B n).measure := by
      have hFnc : F n = fun t : ℝ≥0 => B n t := funext (fun t => (hBF n t).symm)
      exact (congrArg pathMeasure hFnc).trans (Noba2021.Bridges.atomStieltjesBridge (B n) (hB n)).1
    simp only [leg,hdT,hM,q]
  refine ⟨run A hA (fun n => CL n (z n)) (fun n t => (hLeg n t).1)
    (fun t => π.L t ω) hPol.1 hPol.2.2.1 hPol.2.2.2.2.1 (fun t => by simpa only [N,Real.toNNReal_coe] using (hForm' t).1),
    run R hR (fun n => CR n (z n)) (fun n t => (hLeg n t).2)
    (fun t => π.R t ω) hPol.2.1 hPol.2.2.2.1 hPol.2.2.2.2.2 (fun t => by simpa only [N,Real.toNNReal_coe] using (hForm' t).2)⟩
