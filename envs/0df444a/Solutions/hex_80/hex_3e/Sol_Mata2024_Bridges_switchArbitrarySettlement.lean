-- Prove2me | solution 1 for Mata2024.Bridges.switchArbitrarySettlement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:33.853283+00:00
-- url     : https://prove2.me/submissions/0eb93b4d-722f-43bc-89bf-68a8ff42aae5

import Theorems.hex_77.hex_78.Thm_Mata2024_Bridges_rawPolicyLegSettlement
import Theorems.hex_f3.hex_cf.Thm_Mata2024_Bridges_switchFirstHeadLaw
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (x : ℝ)
    (π : Policy Ω) (hπ : switchAdmissible S i x π)
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hFirst : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω))
    (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (hOne : ∀ᵐ ω ∂S.Psingle i, ∀ t,
      ρ.L t ω = L (t,fun s => (S.single i).X s ω) ∧ ρ.R t ω = R (t,fun s => (S.single i).X s ω)) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable B ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
        B (T,fun t => (S.single i).X t ω) =
          x+(S.single i).X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
          leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ)) ∧
      ∀ j, i ≠ j →
        let D := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
        let T := (expMeasure (exitRate S i)).map Real.toNNReal
        let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • T).prod (D.prod (S.jumpLaw i j))
        let H (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
        ∀ (y : ℝ≥0×(ℝ≥0→ℝ)×ℝ→ℝ), Measurable y →
          (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
            y (H ω) = x+S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω -
              leftLim (fun s : ℝ => π.L s.toNNReal ω) (S.hold 0 ω:ℝ) +
              leftLim (fun s : ℝ => π.R s.toNNReal ω) (S.hold 0 ω:ℝ)) →
          ∀ᵐ a ∂μ, y a = B (a.1,a.2.1)+a.2.2 := by
  obtain ⟨B,hmB,hB⟩ := Mata2024.Bridges.rawPolicyLegSettlement x L R hmL hmR
  refine ⟨B,hmB,?_,?_⟩
  · filter_upwards [hρ.1.2.2,(S.single i).levy.cadlag_ae,hOne] with ω ho hCd hF
    intro T ht
    exact hB T _ ht (fun t => (hCd t).1) (fun t => ρ.L t ω) (fun t => ρ.R t ω)
      ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 (fun t _ => hF t)
  · intro j hij
    dsimp only
    intro y hmy hEq
    let H (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    have hLaw := Mata2024.Bridges.switchFirstHeadLaw S hS i j hij
    have H₀ := hS
    obtain ⟨_,hE,_,hZ,hD,hMark,hPath,_,hCad,_,_,_,_⟩ := H₀
    have hmH : Measurable H := (hZ 0).2.prodMk ((hD 0 i).prodMk (hMark 0 i j))
    have hm : Measurable (fun a : ℝ≥0×(ℝ≥0→ℝ)×ℝ => B (a.1,a.2.1)+a.2.2) :=
      (hmB.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add (measurable_snd.comp measurable_snd)
    rw [← hLaw,ae_map_iff hmH.aemeasurable (measurableSet_eq_fun hmy hm)]
    filter_upwards [ae_restrict_of_ae hEq,ae_restrict_of_ae hFirst,ae_restrict_of_ae (hPath i),
      ae_restrict_of_ae (hCad i),ae_restrict_of_ae hπ.1.2.2,
      ae_restrict_mem ((hE {j}).preimage (hZ 1).1)] with ω hey hF hP hCd ho hj
    change S.state 1 ω = j at hj
    rw [hey hj]
    have he := hB (S.hold 0 ω) (S.driver (0,i) ω) (hP.2.1 0).1
      (fun t => ((hCd 0 i).2 t).1) (fun t => π.L t ω) (fun t => π.R t ω)
      ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hF
    change _ = B (S.hold 0 ω,S.driver (0,i) ω)+S.mark (0,i,j) ω
    rw [he]
    ring
