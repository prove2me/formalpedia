-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.exists_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:04:08.789107+00:00
-- url     : https://prove2.me/submissions/b0631605-68e8-44ce-9016-0adf403dfe37

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l : ℕ) [Fact l.Prime] :
    ∃ χ : ℤ_[l]ˣ, PadicInt.valuation ((χ : ℤ_[l]) - 1) = 1 := by
  have hu : IsUnit (1 + (l : ℤ_[l])) := by
    rw [PadicInt.isUnit_iff]
    have h1 : ‖(l : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_p]
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast (Fact.out : l.Prime).one_lt
    have h2 : ‖(1 : ℤ_[l]) + l‖ = max ‖(1 : ℤ_[l])‖ ‖(l : ℤ_[l])‖ :=
      PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact h1.ne')
    rw [h2, norm_one]; exact max_eq_left h1.le
  refine ⟨hu.unit, ?_⟩
  have : ((hu.unit : ℤ_[l]ˣ) : ℤ_[l]) - 1 = (l : ℤ_[l]) := by
    rw [IsUnit.unit_spec]; ring
  rw [this]; exact PadicInt.valuation_p
end Formalism.MainNotions.WachCoordinates
