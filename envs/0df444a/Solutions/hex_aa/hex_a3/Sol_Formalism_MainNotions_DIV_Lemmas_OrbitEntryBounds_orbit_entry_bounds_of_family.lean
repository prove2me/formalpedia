-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds.orbit_entry_bounds_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:45.035132+00:00
-- url     : https://prove2.me/submissions/cfac6515-d9fd-4485-92bc-0b92e6ae185a

import Definitions.hex_20.hex_a3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddUp
import Definitions.hex_b4.hex_f3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddOne
import Definitions.hex_1c.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestr
import Definitions.hex_e3.hex_ef.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestrOne
import Definitions.hex_3a.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EntAtD
import Definitions.hex_c7.hex_e1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumOrbC
import Definitions.hex_17.hex_ab.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbBoundF
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_0b.hex_81.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeThetaOfShape
import Definitions.hex_77.hex_78.Def_Development_AutomorphicArithmetic_OrbitLabellings_FInertSubEatILeOrbitAverageSubErrors
import Definitions.hex_92.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_OrbitEntryBounds
import Theorems.hex_96.hex_c2.Thm_Formalism_MainNotions_DIV_Lemmas_OrbitEntryBounds_addition_bound_holds
import Theorems.hex_71.hex_32.Thm_Formalism_MainNotions_DIV_Lemmas_OrbitEntryBounds_orbitsAddAtConjugate_ent
import Theorems.hex_b8.hex_1f.Thm_Formalism_MainNotions_DIV_Lemmas_OrbitEntryBounds_restriction_bound_holds
import Theorems.hex_b6.hex_26.Thm_Formalism_MainNotions_DIV_Lemmas_OrbitEntryBounds_orbit_restriction_at_conjugate
import Theorems.hex_51.hex_df.Thm_Formalism_MainNotions_DIV_Lemmas_OrbitEntryBounds_entry_divisor_bound_holds
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a7.hex_eb.Thm_PI_OrbAddOne
import Theorems.hex_6d.hex_84.Thm_PI_OrbAddUp
import Theorems.hex_00.hex_db.Thm_PI_OrbBoundF
import Theorems.hex_34.hex_06.Thm_PI_OrbRestr
import Theorems.hex_43.hex_86.Thm_PI_OrbRestrOne
import Theorems.hex_f7.hex_a4.Thm_PI_SumOrbC
import Theorems.hex_da.hex_ce.Thm_UpperTheory_fInert_sub_eatI_le_orbit_average_sub_errors
import Theorems.hex_7a.hex_d1.Thm_UpperTheory_kvalGe_theta_of_shape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
private theorem entry_number_bound_holds (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (E : OrbitPlaces.Ent D) (ce : ErrC) (C6 C : ℝ)
    (hS : OrbitPlaces.Shape D L X E) (hC : OrbitPlaces.CLarge C6 C K ce) : OrbitPlaces.ScaledGeneratorsInSup E L K ce := by
  intro p hp h5 hcs hpX u i hi
  exact ⟨fun Th hTh => UpperTheory.kvalGe_theta_of_shape D L X E hS p h5 hcs.1 hcs.2.2 hpX u i hi Th hTh,
    fun hL => UpperTheory.fInert_sub_eatI_le_orbit_average_sub_errors D L X K E ce C6 C hS hC hL p hp.out h5 hcs hpX i hi⟩
end Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (E : OrbitPlaces.Ent D) (ce : ErrC) (C6 C : ℝ)
    (hF : OrbitPlaces.OrbitValuationBound E X K ce) (hs : OrbitPlaces.ThetaKernelShapeAtD E Dx) (hS : OrbitPlaces.Shape D L X E) (hC : OrbitPlaces.CLarge C6 C K ce) :
    OrbitPlaces.Core D L X K Dx E ce C :=
  ⟨addition_bound_holds D E, orbitsAddAtConjugate_ent D E, restriction_bound_holds D E, orbit_restriction_at_conjugate D E, hF, entry_divisor_bound_holds D E Dx hs,
    PI.SumOrbC D L X K ce E C6 C hS hC, entry_number_bound_holds D L X K E ce C6 C hS hC⟩
end Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
