-- Prove2me | solution 1 for CustomHedge.Exist.Supplement.lemma_ec1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:08.37039+00:00
-- url     : https://prove2.me/submissions/679f9d4f-be5e-47eb-8767-7a880d784c57

import Mathlib
import Definitions.hex_2d.hex_32.Def_CustomHedge_Exist_Model
import Definitions.hex_3e.hex_29.Def_CustomHedge_Exist_Supplement_Value

open CustomHedge
open CustomHedge.Exist
open CustomHedge.Exist.Supplement

open MeasureTheory ProbabilityTheory

variable {Ω EX EY EI : Type*} [MeasurableSpace Ω] [MeasurableSpace EX]
  [MeasurableSpace EY] [MeasurableSpace EI]

/-- Lemma EC.1 (p. ec26). For every `P ∈ L²(Ω)` with `E_Q[P] = 0`,
`U(π + P) - U(π) = (a/2) (E[K₀²] - E[(P₀ + K₀)²])`, where `P₀ = P - E[P]` (EC.31). -/
theorem solution (M : Market Ω EX EY EI) (hS : M.Standing) (Pc : Ω → ℝ)
    (hP : MemLp Pc 2 M.P) (hQ : M.EQ Pc = 0) :
    M.U (M.pos + Pc) - M.U M.pos =
      M.a / 2 * (∫ ω, K0 M ω ^ 2 ∂M.P -
        ∫ ω, ((Pc ω - ∫ ω', Pc ω' ∂M.P) + K0 M ω) ^ 2 ∂M.P) := by
          obtain ⟨hprob, -, -, -, -, hf, hDm, -, hD1, hD, -, ha⟩ := hS
          set f := M.pos with hfdef
          set D := M.D
          set mf := ∫ ω, f ω ∂M.P
          set mp := ∫ ω, Pc ω ∂M.P
          set c := M.rho / M.a
          have hQ' : ∫ ω, Pc ω * D ω ∂M.P = 0 := hQ
          have hfi : Integrable f M.P := hf.integrable (by norm_num)
          have hpi : Integrable Pc M.P := hP.integrable (by norm_num)
          have hDi : Integrable D M.P := hD.integrable (by norm_num)
          have hF0 : MemLp (fun ω => f ω - mf) 2 M.P := hf.sub (memLp_const mf)
          have hP0 : MemLp (fun ω => Pc ω - mp) 2 M.P := hP.sub (memLp_const mp)
          have hD0 : MemLp (fun ω => D ω - 1) 2 M.P := hD.sub (memLp_const 1)
          have hKint : ∫ ω, M.K ω ∂M.P = mf + c := by
            show ∫ ω, (f ω + c * D ω) ∂M.P = mf + c
            rw [integral_add hfi (hDi.const_mul c), integral_const_mul, hD1, mul_one]
          have hK0 : ∀ ω, K0 M ω = (f ω - mf) + c * (D ω - 1) := by
            intro ω
            show M.K ω - ∫ ω', M.K ω' ∂M.P = _
            rw [hKint]
            show f ω + c * D ω - (mf + c) = _
            ring
          have i1 : Integrable (fun ω => (Pc ω - mp) ^ 2) M.P := hP0.integrable_sq
          have i2 : Integrable (fun ω => (f ω - mf) ^ 2) M.P := hF0.integrable_sq
          have i3 : Integrable (fun ω => (f ω - mf) * (Pc ω - mp)) M.P := hF0.integrable_mul hP0
          have i4 : Integrable (fun ω => (Pc ω - mp) * (D ω - 1)) M.P := hP0.integrable_mul hD0
          have i5 : Integrable (fun ω => (D ω - 1) ^ 2) M.P := hD0.integrable_sq
          have i6 : Integrable (fun ω => (f ω - mf) * (D ω - 1)) M.P := hF0.integrable_mul hD0
          have iPD : Integrable (fun ω => Pc ω * D ω) M.P := hP.integrable_mul hD
          have iS : Integrable (fun ω => (Pc ω - mp) ^ 2 + 2 * ((f ω - mf) * (Pc ω - mp))) M.P :=
            i1.add (i3.const_mul 2)
          have iK2 : Integrable (fun ω => K0 M ω ^ 2) M.P := by
            have : (fun ω => K0 M ω ^ 2) = fun ω => (f ω - mf) ^ 2 + 2 * c * ((f ω - mf) * (D ω - 1))
                + c ^ 2 * (D ω - 1) ^ 2 := by
              funext ω; rw [hK0]; ring
            rw [this]
            exact (i2.add (i6.const_mul _)).add (i5.const_mul _)
          have iPK2 : Integrable (fun ω => ((Pc ω - mp) + K0 M ω) ^ 2) M.P := by
            have : (fun ω => ((Pc ω - mp) + K0 M ω) ^ 2) = fun ω => ((Pc ω - mp) ^ 2
                + 2 * ((f ω - mf) * (Pc ω - mp)) + 2 * c * ((Pc ω - mp) * (D ω - 1))) + K0 M ω ^ 2 := by
              funext ω; rw [hK0]; ring
            rw [this]
            exact (iS.add (i4.const_mul _)).add iK2
          have hPD0 : ∫ ω, (Pc ω - mp) * (D ω - 1) ∂M.P = -mp := by
            have : (fun ω => (Pc ω - mp) * (D ω - 1)) = fun ω => (Pc ω * D ω - Pc ω) - (mp * D ω - mp) := by
              funext ω; ring
            have j1 : Integrable (fun ω => Pc ω * D ω - Pc ω) M.P := iPD.sub hpi
            have j2 : Integrable (fun ω => mp * D ω - mp) M.P := (hDi.const_mul mp).sub (integrable_const mp)
            have j3 : Integrable (fun ω => mp * D ω) M.P := hDi.const_mul mp
            rw [this, integral_sub j1 j2, integral_sub iPD hpi, integral_sub j3 (integrable_const mp),
              integral_const_mul, hQ', hD1]
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
            show 0 - mp - (mp * 1 - mp) = -mp
            ring
          have hR : ∫ ω, K0 M ω ^ 2 ∂M.P - ∫ ω, ((Pc ω - mp) + K0 M ω) ^ 2 ∂M.P =
              -∫ ω, ((Pc ω - mp) ^ 2 + 2 * ((f ω - mf) * (Pc ω - mp))) ∂M.P + 2 * c * mp := by
            rw [← integral_sub iK2 iPK2]
            have : (fun ω => K0 M ω ^ 2 - ((Pc ω - mp) + K0 M ω) ^ 2) = fun ω =>
                -((Pc ω - mp) ^ 2 + 2 * ((f ω - mf) * (Pc ω - mp))) - 2 * c * ((Pc ω - mp) * (D ω - 1)) := by
              funext ω; rw [hK0]; ring
            have j1 : Integrable (fun ω => -((Pc ω - mp) ^ 2 + 2 * ((f ω - mf) * (Pc ω - mp)))) M.P := iS.neg
            have j2 : Integrable (fun ω => 2 * c * ((Pc ω - mp) * (D ω - 1))) M.P := i4.const_mul _
            rw [this, integral_sub j1 j2, integral_neg, integral_const_mul, hPD0]
            ring
          have hfm : AEMeasurable f M.P := hf.aestronglyMeasurable.aemeasurable
          have hpm : AEMeasurable Pc M.P := hP.aestronglyMeasurable.aemeasurable
          have hsum : ∫ ω, (f + Pc) ω ∂M.P = mf + mp := by
            show ∫ ω, (f ω + Pc ω) ∂M.P = mf + mp
            exact integral_add hfi hpi
          have hVar : variance (f + Pc) M.P - variance f M.P =
              ∫ ω, ((Pc ω - mp) ^ 2 + 2 * ((f ω - mf) * (Pc ω - mp))) ∂M.P := by
            rw [variance_eq_integral (hfm.add hpm), variance_eq_integral hfm, hsum,
              ← integral_sub (f := fun ω => ((f + Pc) ω - (mf + mp)) ^ 2) ?_ i2]
            · congr 1
              funext ω
              simp only [Pi.add_apply]
              ring
            · have := (hF0.add hP0).integrable_sq
              refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
              simp only [Pi.add_apply]
              ring
          have hL : M.U (f + Pc) - M.U f = M.rho * mp - M.a / 2 * (variance (f + Pc) M.P - variance f M.P) := by
            unfold Market.U
            rw [hsum]
            ring
          rw [hL, hVar, hR]
          have hc : M.a * c = M.rho := by
            simp only [c]; field_simp
          linear_combination (-mp) * hc
