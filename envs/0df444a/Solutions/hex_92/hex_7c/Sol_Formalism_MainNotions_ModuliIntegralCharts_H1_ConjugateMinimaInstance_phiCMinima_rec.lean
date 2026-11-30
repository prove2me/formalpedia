-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.phiCMinima_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:34:08.19803+00:00
-- url     : https://prove2.me/submissions/337ee7d1-8339-4cc2-af64-18b6a2edaa89

import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
import Definitions.hex_80.hex_58.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinima
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Theorems.hex_ad.hex_b7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_phiCMinima_loc
import Theorems.hex_8b.hex_4d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_phiC_rec_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance
open NumberField Formalism.MainNotions.ModuliIntegralCharts Formalism.BasicNotions
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j) (hj : j < D.R.m)
    (la : IsDedekindDomain.HeightOneSpectrum (𝓞 B.KO)) (y : X.Pt la) :
    ∃ v : Fin (Module.finrank ℤ ((P.loc X.dat (WeightAlgebra.resCh la)).Ylat (X.pt66 la y))) →
        (P.loc X.dat (WeightAlgebra.resCh la)).Ylat (X.pt66 la y), LinearIndependent ℤ v ∧
      ∀ i, (eWL B.KO la : ℝ) * ((P.loc X.dat (WeightAlgebra.resCh la)).be (X.pt66 la y) (v i) (v i) / 2) ≤
        (|(NumberField.discr D.host.E : ℝ)| ^ ((2 : ℝ) / Module.finrank ℚ D.host.E)) /
            (2 * Module.finrank ℚ D.host.E) *
          (Module.finrank ℤ ((P.loc X.dat (WeightAlgebra.resCh la)).Ylat (X.pt66 la y)) : ℝ) ^ 2 * X.phiC la y := by
  obtain ⟨v, hv, hb⟩ := phiCMinima_loc D (P.loc X.dat (WeightAlgebra.resCh la)) (X.pt66 la y)
  refine ⟨v, hv, fun i => ?_⟩
  rw [phiC_rec_eq X hj la y]
  have he : (0 : ℝ) ≤ (eWL B.KO la : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left (hb i) he
  calc (eWL B.KO la : ℝ) * ((P.loc X.dat (WeightAlgebra.resCh la)).be (X.pt66 la y) (v i) (v i) / 2)
      ≤ (eWL B.KO la : ℝ) * ((|(NumberField.discr D.host.E : ℝ)| ^ ((2 : ℝ) / Module.finrank ℚ D.host.E)) /
            (2 * Module.finrank ℚ D.host.E) *
          (Module.finrank ℤ ((P.loc X.dat (WeightAlgebra.resCh la)).Ylat (X.pt66 la y)) : ℝ) ^ 2 *
            (P.loc X.dat (WeightAlgebra.resCh la)).phiCy (X.pt66 la y)) := this
    _ = _ := by ring
end Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance
