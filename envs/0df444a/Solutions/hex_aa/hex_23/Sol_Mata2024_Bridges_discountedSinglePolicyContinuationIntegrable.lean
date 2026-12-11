-- Prove2me | solution 1 for Mata2024.Bridges.discountedSinglePolicyContinuationIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T22:11:11.974247+00:00
-- url     : https://prove2.me/submissions/e07173d0-a413-497f-9306-017a0da36bb5

import Theorems.hex_73.hex_4c.Thm_Mata2024_Bridges_discountedLevyLevelOccupationFinite
import Theorems.hex_25.hex_c7.Thm_Mata2024_Bridges_discountedRegulatorOccupationFinite
import Theorems.hex_11.hex_f2.Thm_Mata2024_Bridges_stieltjesLeftLimitAEOccupation
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Integrable (M.X 1) P)
    (ρ : Policy Ω) (x q : ℝ) (hq : 0 < q) (hρ : Admissible M q x ρ)
    (J : Measure ℝ) [IsProbabilityMeasure J] (hJ : Integrable id J)
    (w : ℝ→ℝ) (hmw : Measurable w) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : ∀ z, |w z| ≤ a+b*|z|)
    (B : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmB : Measurable B)
    (hB : ∀ᵐ ω ∂P, ∀ T > (0:ℝ≥0),
      B (T,fun t => M.X t ω) =
        x+M.X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
        leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ))
    (X : Ω×ℝ≥0→ℝ) (hmX : Measurable X) (hX : ∀ᵐ ω ∂P, ∀ t, X (ω,t) = M.X t ω)
    (R : Ω×ℝ≥0→ℝ) (hmR : Measurable R) (hR : ∀ᵐ ω ∂P, ∀ t, R (ω,t) = ρ.R t ω) :
    let Dlaw := P.map (fun ω t => M.X t ω)
    Integrable (fun z : ℝ×(ℝ≥0→ℝ)×ℝ =>
      Real.exp (-q*z.1)*w (B (z.1.toNNReal,z.2.1)+z.2.2))
      ((volume.restrict (Ici (0:ℝ))).prod (Dlaw.prod J)) := by
  dsimp only
  let μ := volume.restrict (Ici (0:ℝ))
  let p (ω : Ω) (t : ℝ≥0) := M.X t ω
  let D (t : ℝ) := Real.exp (-q*t)
  let K (z : ℝ×(ℝ≥0→ℝ)×ℝ) := D z.1 * w (B (z.1.toNNReal,z.2.1)+z.2.2)
  let C (z : (ℝ×Ω)×ℝ) := (z.1.1,p z.1.2,z.2)
  have hmp : Measurable p := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hmD : Measurable D := Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hmK : Measurable K := (hmD.comp measurable_fst).mul (hmw.comp ((hmB.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).add
      (measurable_snd.comp measurable_snd)))
  have hmC : Measurable C := (measurable_fst.comp measurable_fst).prodMk
    ((hmp.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hm : ((μ.prod P).prod J).map C = μ.prod ((P.map p).prod J) := by
    let T : ℝ×Ω×ℝ → ℝ×(ℝ≥0→ℝ)×ℝ := Prod.map id (Prod.map p id)
    have hmp' : Measurable (fun z : Ω×ℝ => (p z.1,z.2)) := (hmp.comp measurable_fst).prodMk measurable_snd
    have e : C = T ∘ MeasurableEquiv.prodAssoc := rfl
    rw [e,← Measure.map_map (show Measurable T from measurable_id.prodMap hmp') MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc μ P J).map_eq]
    change (μ.prod (P.prod J)).map (Prod.map id (Prod.map p id)) = _
    rw [← Measure.map_prod_map μ (P.prod J) measurable_id (show Measurable (Prod.map p id) from hmp'),Measure.map_id,
      ← Measure.map_prod_map P J hmp measurable_id,Measure.map_id]
  rw [← hm,integrable_map_measure hmK.aestronglyMeasurable hmC.aemeasurable]
  have hExp : Integrable D μ := by
    change Integrable D (volume.restrict (Ici (0:ℝ)))
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0
  have hI : Integrable (fun z : ℝ×Ω => D z.1) (μ.prod P) := hExp.comp_fst P
  let N : Noba2021.Model P F :=
    ⟨M.X, M.γ, M.σ2, M.ν, M.levy, M.adapted, M.triplet, M.natural, M.rightContinuous⟩
  have hIX := (Mata2024.Bridges.discountedLevyLevelOccupationFinite P F N hM q hq X hmX hX).swap
  have hIR := (Mata2024.Bridges.discountedRegulatorOccupationFinite P q hq ρ.R R hmR
    (by filter_upwards [hρ.1.2.2,hR] with ω ho hr; exact
      ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2,fun t => (hr t).symm⟩) hρ.2.2).swap
  have hM' := hI.mul_prod hJ.abs
  have H := ((((hI.comp_fst J).const_mul (a+b*|x|)).add
    ((hIX.abs.comp_fst J).const_mul b)).add ((hIR.abs.comp_fst J).const_mul b)).add
    (hM'.const_mul b)
  refine H.mono' (hmK.comp hmC).aestronglyMeasurable ?_
  have hReserve : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, B (t.toNNReal,p ω) = reserve M x ρ t.toNNReal ω ∧
        0 ≤ reserve M x ρ t.toNNReal ω ∧
        X (ω,t.toNNReal) = M.X t.toNNReal ω ∧ R (ω,t.toNNReal) = ρ.R t.toNNReal ω := by
    filter_upwards [hρ.1.2.2,hρ.2.1,hB,hX,hR] with ω ho hNonneg hA hx hr
    obtain ⟨U,_,hU,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes
      (fun t => ρ.L t ω) ho.1 ho.2.2.1 ho.2.2.2.2.1
    obtain ⟨V,_,hV,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes
      (fun t => ρ.R t ω) ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2
    have hL := Mata2024.Bridges.stieltjesLeftLimitAEOccupation U _ hU
    have hR' := Mata2024.Bridges.stieltjesLeftLimitAEOccupation V _ hV
    have hPos : ∀ᵐ t : ℝ ∂μ, 0 < t := by
      have hz : ∀ᵐ t : ℝ ∂μ, t ≠ 0 :=
        ae_restrict_of_ae ((Set.countable_singleton (0:ℝ)).ae_notMem volume)
      filter_upwards [hz,ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with t ht he
      exact lt_of_le_of_ne he ht.symm
    filter_upwards [hL,hR',hPos] with t hl hr' ht
    have h := hA t.toNNReal (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal _ ht.le,hl,hr'] at h
    exact ⟨h,(hNonneg t.toNNReal),hx _,hr _⟩
  have hRelax : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ,
      0 ≤ B (t.toNNReal,p ω) ∧ B (t.toNNReal,p ω) ≤ |x|+|X (ω,t.toNNReal)|+|R (ω,t.toNNReal)| := by
    filter_upwards [hReserve,hρ.1.2.2] with ω h ho
    filter_upwards [h] with t h
    have hL : 0 ≤ ρ.L t.toNNReal ω := ho.2.2.1.trans (ho.1 bot_le)
    rw [h.1,h.2.2.1,h.2.2.2]
    exact ⟨h.2.1,by unfold reserve; linarith [le_abs_self x,le_abs_self (M.X t.toNNReal ω),le_abs_self (ρ.R t.toNNReal ω)]⟩
  let A (z : ℝ×Ω) := B (z.1.toNNReal,p z.2)
  let G (z : ℝ×Ω) := |x|+|X (z.2,z.1.toNNReal)|+|R (z.2,z.1.toNNReal)|
  have hmA : Measurable A := hmB.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (hmp.comp measurable_snd))
  have hmG : Measurable G := (measurable_const.add ((hmX.comp
    (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))).abs)).add
    ((hmR.comp (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))).abs)
  have hE : ∀ᵐ z ∂μ.prod P, 0 ≤ A z ∧ A z ≤ G z := by
    have hm : MeasurableSet {z : ℝ×Ω | 0 ≤ A z ∧ A z ≤ G z} :=
      (measurableSet_le (show Measurable (fun _ : ℝ×Ω => (0:ℝ)) from measurable_const) hmA).inter
        (measurableSet_le hmA hmG)
    rw [← (Measure.measurePreserving_swap (μ:=P) (ν:=μ)).map_eq,
      ae_map_iff measurable_swap.aemeasurable hm]
    apply (Measure.ae_prod_iff_ae_ae (hm.preimage measurable_swap)).mpr
    exact hRelax
  have E : Measurable (fun z : (ℝ×Ω)×ℝ =>
      (a+b*|x|)*D z.1.1 + b*|D z.1.1*X (z.1.2,z.1.1.toNNReal)| +
      b*|D z.1.1*R (z.1.2,z.1.1.toNNReal)| + b*(D z.1.1*|z.2|)) := by fun_prop
  change ∀ᵐ z ∂(μ.prod P).prod J, ‖(K ∘ C) z‖ ≤
    (a+b*|x|)*D z.1.1 + b*|D z.1.1*X (z.1.2,z.1.1.toNNReal)| +
      b*|D z.1.1*R (z.1.2,z.1.1.toNNReal)| + b*(D z.1.1*|z.2|)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le ((hmK.comp hmC).norm) E)).mpr
  filter_upwards [hE] with z hz
  exact Eventually.of_forall (fun m => by
    have hD : 0 ≤ D z.1 := Real.exp_nonneg _
    have hA' := abs_add_le (A z) m
    rw [abs_of_nonneg hz.1] at hA'
    have hW' := (hW (A z+m)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hA'.trans (add_le_add hz.2 le_rfl)) hb))
    have h := mul_le_mul_of_nonneg_left hW' hD
    simp only [Function.comp_def,K,C,A,Real.norm_eq_abs,abs_mul,abs_of_nonneg hD]
    dsimp [G] at h
    nlinarith)
