-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_X_a7c2ed466746
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:59:17.124715+00:00
-- url     : https://prove2.me/submissions/db87be68-093b-4cff-8d45-c64818505a5c

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b8.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeGeoNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime geoNum divSupp multAt)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
theorem _root_.solution {n : ℕ} (i : Fin n) :
    ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (X ⟨(), i⟩ : MRing (PBlk n)) (fun _ => 1) := by
  intro m hm k
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_apply, if_neg]
    intro h
    exact hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
  · simp
end GroundTheory.Heights₂.Heights.ObjectsChow
