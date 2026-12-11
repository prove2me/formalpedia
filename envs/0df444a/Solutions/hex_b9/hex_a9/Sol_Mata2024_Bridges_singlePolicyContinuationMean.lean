-- Prove2me | solution 1 for Mata2024.Bridges.singlePolicyContinuationMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:19.671502+00:00
-- url     : https://prove2.me/submissions/4a3f9c54-0f78-42ff-a601-497dc340764e

import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_11.hex_f2.Thm_Mata2024_Bridges_stieltjesLeftLimitAEOccupation
import Theorems.hex_cd.hex_77.Thm_Mata2024_Bridges_exponentialProductSignedOccupation
import Theorems.hex_27.hex_39.Thm_Mata2024_Bridges_integrableTripleFubini
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (π : Policy Ω) (x q r : ℝ) (hr : 0 < r)
    (J : Measure ℝ) [IsProbabilityMeasure J] (w : ℝ→ℝ) (hmw : Measurable w)
    (B : ℝ≥0×(ℝ≥0→ℝ) → ℝ) (hmB : Measurable B)
    (hB : ∀ᵐ ω ∂P, ∀ T > (0:ℝ≥0),
        B (T,fun t => M.X t ω) =
          x+M.X T ω-leftLim (fun s : ℝ => π.L s.toNNReal ω) (T:ℝ)+
          leftLim (fun s : ℝ => π.R s.toNNReal ω) (T:ℝ))
    (hPolicy : ∀ᵐ ω ∂P,
      (Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t) ∧
      (Monotone (fun t => π.R t ω) ∧ 0 ≤ π.R 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t)) :
    let Tlaw := (expMeasure r).map Real.toNNReal
    let Dlaw := P.map (fun ω t => M.X t ω)
    let g (p : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := w (B (p.1,p.2.1)+p.2.2)
    Integrable (fun p => Real.exp (-q*(p.1:ℝ))*g p) (Tlaw.prod (Dlaw.prod J)) →
    let U (t : ℝ) (ω : Ω) := Real.exp (-(q+r)*t) *
      (∫ z, w (reserve M x π t.toNNReal ω+z) ∂J)
    ((∫ p,Real.exp (-q*(p.1:ℝ))*g p ∂Tlaw.prod (Dlaw.prod J)) =
      r*fullOccupation M (q+r) x π (fun u => ∫ z,w (u+z) ∂J)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun t => U t ω) (Ici (0:ℝ))) ∧
    Integrable (fun ω => ∫ t in Ici (0:ℝ),U t ω) P ∧
    ∃ G : Ω×ℝ→ℝ, Measurable G ∧ Integrable G (P.prod (volume.restrict (Ici (0:ℝ)))) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), G (ω,t) = U t ω := by
  dsimp only
  intro hInt
  let Tlaw := (expMeasure r).map Real.toNNReal
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let Dlaw := P.map X
  let g (p : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := w (B (p.1,p.2.1)+p.2.2)
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  letI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hmX.aemeasurable
  have hmG : Measurable g := hmw.comp ((hmB.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).add (measurable_snd.comp measurable_snd))
  let μ := volume.restrict (Ici (0:ℝ))
  let k (p : ℝ×(ℝ≥0→ℝ)×ℝ) := Real.exp (-(q+r)*p.1)*g (p.1.toNNReal,p.2)
  have hk : Measurable k := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_fst)).mul (hmG.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have H := Mata2024.Bridges.exponentialProductSignedOccupation (Dlaw.prod J) q r hr g hmG hInt
  have HK : Integrable k (μ.prod (Dlaw.prod J)) := H.1
  have H₀ := Mata2024.Bridges.integrableTripleFubini μ Dlaw J k HK
  have hrw : (∫ p, (∫ t,k (t,p) ∂μ) ∂Dlaw.prod J) =
        ∫ Y, (∫ t,(∫ m,k (t,Y,m) ∂J) ∂μ) ∂Dlaw :=
    (integral_prod_symm k HK).symm.trans H₀.2
  have hmK : StronglyMeasurable (fun Y : ℝ≥0→ℝ => ∫ t,(∫ m,k (t,Y,m) ∂J) ∂μ) := by
    have H₁ : StronglyMeasurable (fun z : (ℝ×(ℝ≥0→ℝ))×ℝ => k (z.1.1,z.1.2,z.2)) :=
      (hk.comp MeasurableEquiv.prodAssoc.measurable).stronglyMeasurable
    exact H₁.integral_prod_right'.integral_prod_left'
  let U (t : ℝ) (ω : Ω) := Real.exp (-(q+r)*t)*(∫ z,w (reserve M x π t.toNNReal ω+z) ∂J)
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, (∫ m,k (t,X ω,m) ∂J) = U t ω := by
    filter_upwards [hPolicy,hB] with ω hC hA
    obtain ⟨L,_,hL,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes
      (fun t => π.L t ω) hC.1.1 hC.1.2.1 hC.1.2.2
    obtain ⟨R,_,hR,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes
      (fun t => π.R t ω) hC.2.1 hC.2.2.1 hC.2.2.2
    have hL' := Mata2024.Bridges.stieltjesLeftLimitAEOccupation L _ hL
    have hR' := Mata2024.Bridges.stieltjesLeftLimitAEOccupation R _ hR
    have hPos : ∀ᵐ t : ℝ ∂μ, 0 < t := by
      have hz : ∀ᵐ t : ℝ ∂μ, t ≠ 0 :=
        ae_restrict_of_ae ((Set.countable_singleton (0:ℝ)).ae_notMem volume)
      filter_upwards [hz,ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with t ht he
      exact lt_of_le_of_ne he ht.symm
    filter_upwards [hL',hR',hPos] with t hl hr ht
    have hE := hA t.toNNReal (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal _ ht.le,hl,hr] at hE
    have eq : B (t.toNNReal,X ω) = reserve M x π t.toNNReal ω := by
      unfold reserve X
      linarith
    simp only [U,k,g,eq,integral_const_mul]
  have hEqInt : ∀ᵐ ω ∂P, (∫ t, (∫ m,k (t,X ω,m) ∂J) ∂μ) = ∫ t,U t ω ∂μ :=
    hEq.mono (fun _ hw => integral_congr_ae hw)
  have hHi : ∀ᵐ ω ∂P, IntegrableOn (fun t => U t ω) (Ici (0:ℝ)) := by
    filter_upwards [ae_of_ae_map hmX.aemeasurable H₀.1.prod_left_ae,hEq] with ω hω ho
    exact hω.congr ho
  have hOi : Integrable (fun ω => ∫ t,U t ω ∂μ) P := by
    have H := H₀.1.integral_prod_right
    exact (H.comp_measurable hmX).congr hEqInt
  let G (z : Ω×ℝ) := ∫ m,k (z.2,X z.1,m) ∂J
  have hmK' : Measurable (fun z : (ℝ×(ℝ≥0→ℝ))×ℝ => k (z.1.1,z.1.2,z.2)) :=
    hk.comp MeasurableEquiv.prodAssoc.measurable
  have hmG : Measurable G := hmK'.stronglyMeasurable.integral_prod_right'.measurable.comp
    (measurable_snd.prodMk (hmX.comp measurable_fst))
  have hiG : Integrable G (P.prod μ) := by
    let D (z : Ω×ℝ) := (X z.1,z.2)
    have hD : Measurable D := (hmX.comp measurable_fst).prodMk measurable_snd
    have H := H₀.1.swap
    have he : (P.prod μ).map D = Dlaw.prod μ := by
      change (P.prod μ).map (Prod.map X id) = _
      rw [← Measure.map_prod_map P μ hmX measurable_id,Measure.map_id]
    rw [← he] at H
    exact H.comp_measurable hD
  refine ⟨?_,hHi,hOi,G,hmG,hiG,hEq⟩
  change (∫ p,Real.exp (-q*(p.1:ℝ))*g p ∂Tlaw.prod (Dlaw.prod J)) = _
  rw [H.2,hrw,integral_map hmX.aemeasurable hmK.aestronglyMeasurable]
  congr 1
  unfold fullOccupation occupation
  simpa only [WithTop.coe_lt_top,if_true,U] using integral_congr_ae hEqInt
