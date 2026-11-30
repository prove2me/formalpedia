-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.D.Moll.step_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:10:07.610288+00:00
-- url     : https://prove2.me/submissions/d3ed19e0-ebdc-4057-bb2f-3010e67d4878

import Mathlib
import Definitions.hex_45.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_MollId
import Definitions.hex_6a.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ExpCombine
import Theorems.hex_43.hex_64.Thm_PositivityTheory_Rg_Sw_WR_D_Moll_exp_combine
import Theorems.hex_fa.hex_2e.Thm_PositivityTheory_Rg_Sw_WR_D_Moll_continuous_gam
import Theorems.hex_b9.hex_2e.Thm_PositivityTheory_Rg_Sw_WR_D_Moll_continuous_ip
import Theorems.hex_b5.hex_da.Thm_PositivityTheory_Rg_Sw_WR_D_Moll_integrable_gauss
import Theorems.hex_26.hex_19.Thm_PositivityTheory_Rg_Sw_WR_D_Moll_norm_cexp_It


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.D PositivityTheory.Rg.Sw.WR.D.Moll
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.D
variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.Sw.WR.D.Moll
theorem _root_.solution (Ψ : X → ℂ) (qq : X → E n) (hΨ : Integrable Ψ μ) (hqq : Measurable qq) (t ε : ℝ) (hε : 0 < ε)
    (β : E n) :
    ∫ y, (∫ x, Ψ x * Complex.exp (Complex.I * t * ip y (qq x)) ∂μ) * gam ε y *
        Complex.exp (-(Complex.I * t * ip β y)) =
      ∫ x, Ψ x * kr ε t (qq x - β) ∂μ := by
  have hfun : ∀ (y : E n) (x : X), Ψ x * Complex.exp (Complex.I * t * ip y (qq x)) * gam ε y *
      Complex.exp (-(Complex.I * t * ip β y)) =
      Ψ x * (gam ε y * Complex.exp (Complex.I * t * ip y (qq x - β))) := by
    intro y x
    rw [← exp_combine]
    ring
  have hL : ∀ y : E n, (∫ x, Ψ x * Complex.exp (Complex.I * t * ip y (qq x)) ∂μ) * gam ε y *
      Complex.exp (-(Complex.I * t * ip β y)) =
      ∫ x, Ψ x * (gam ε y * Complex.exp (Complex.I * t * ip y (qq x - β))) ∂μ := by
    intro y
    rw [← integral_mul_const, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => hfun y x)
  have hm1 : Measurable fun p : E n × X => ip p.1 (qq p.2 - β) :=
    continuous_ip.measurable.comp (measurable_fst.prodMk ((hqq.comp measurable_snd).sub_const β))
  have hm2 : Measurable fun p : E n × X => Complex.exp (Complex.I * t * ip p.1 (qq p.2 - β)) :=
    ((Complex.measurable_ofReal.comp hm1).const_mul (Complex.I * t)).cexp
  have hint : Integrable (fun p : E n × X =>
      Ψ p.2 * (gam ε p.1 * Complex.exp (Complex.I * t * ip p.1 (qq p.2 - β))))
      ((volume : Measure (E n)).prod μ) := by
    refine Integrable.mono ((integrable_gauss (n := n) ε hε).mul_prod hΨ) ?_ ?_
    · exact (hΨ.1.comp_snd (μ := (volume : Measure (E n)))).mul
        ((((continuous_gam ε).measurable.comp measurable_fst).mul hm2).aestronglyMeasurable)
    · refine Eventually.of_forall fun p => ?_
      simp only [norm_mul, norm_cexp_It, mul_one]
      exact le_of_eq (mul_comm _ _)
  simp only [hL, kr, ← integral_const_mul]
  exact integral_integral_swap hint
end PositivityTheory.Rg.Sw.WR.D.Moll
