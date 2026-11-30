-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.repro_setup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:42:15.614705+00:00
-- url     : https://prove2.me/submissions/2090dc04-0422-41de-b910-89799ab58561

import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_91.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepro
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_71.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_AB_le_half
import Theorems.hex_97.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_int_G
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stSInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReproducingFormula
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (haM : aM k r ≤ X.a) :
    IsClosedSubgroup (GV k r) ∧ IsClosedSubgroup (UWset k r D.z) ∧ IsClosedSubgroup (Nset k r) ∧
      (∀ g ∈ GV k r, 1 ≤ gN g) ∧ 0 ≤ X.a ∧
      Integrable (fun y : Mt k r => gN (Matrix.of y) ^ (-(X.a / 2))) D.μG ∧
      Integrable (fun p : Mt k r × Mt k r => gN (Matrix.of p.2 * Matrix.of p.1) ^ (-(X.a / 2)))
        (D.μW.prod D.μN) := by
  have h' := h
  obtain ⟨hB2, -⟩ := h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGI, hGL, -, -, -, hCG, hCN, hCW, -⟩ := hB2
  have ha : 0 ≤ X.a := le_trans (by unfold aM nR; positivity) haM
  have hAB := AB_le_half k r haM
  exact ⟨hCG k r, hCW k r D.z, hCN k r, hGL k r, ha, int_G hGI D.μG D.haarG hAB,
    stSInt h k r Wp D hD (X.a / 2) hAB⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1
