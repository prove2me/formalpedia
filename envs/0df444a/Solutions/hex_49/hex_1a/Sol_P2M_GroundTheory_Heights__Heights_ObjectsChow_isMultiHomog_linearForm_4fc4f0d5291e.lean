-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_linearForm_4fc4f0d5291e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:41.545167+00:00
-- url     : https://prove2.me/submissions/9c1cd0b0-67be-4710-ba29-f2f35cd3b104

import Mathlib
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ac.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsVertPartEq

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
open MvPolynomial NumberField VerticalPartMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
theorem _root_.solution {n : ℕ} (u : Fin n → ℤ) :
    ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (IndefiniteRowSideFullHecke.ArithBezout.linForm u) (fun _ => 1) := by
  classical
  intro m hm k
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [ReciprocityTheory.ChartRestriction.G.Geo.Xc, C_mul_X_eq_monomial] at hi
  have hm' := MvPolynomial.support_monomial_subset hi
  rw [Finset.mem_singleton] at hm'
  subst hm'
  cases k
  simp [Finsupp.single_apply]
end GroundTheory.Heights₂.Heights.ObjectsChow
