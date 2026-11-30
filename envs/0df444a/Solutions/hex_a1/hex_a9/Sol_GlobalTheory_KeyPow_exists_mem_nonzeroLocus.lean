-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_mem_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:02:24.001751+00:00
-- url     : https://prove2.me/submissions/8e377dac-f85a-469b-b870-10e985946803

import Mathlib
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_bd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NilpotentCoordinates
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_isReduced_scheme_of_smooth_of_isIntegrallyClosed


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
open GlobalTheory GlobalTheory.KeyPow
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {K : Type} [Field K]
namespace GlobalTheory.KeyPow
theorem _root_.solution (P : Out.PolAV (Sp K)) (th : P.L.Sec) (h : ∃ i, th.f i ≠ 0) (s : Sp K) :
    ∃ z : P.A.left, P.A.hom z = s ∧ z ∈ Out.nonzeroLocus th := by
  obtain ⟨i, hi⟩ := h
  have := P.isAb.smooth
  have := isReduced_scheme_of_smooth_of_isIntegrallyClosed K P.A.hom
  obtain ⟨z, hz⟩ : ∃ z, z ∈ P.A.left.basicOpen (th.f i) := by
    by_contra hn
    exact hi ((basicOpen_eq_bot_iff _).1 (eq_bot_iff.2 fun z hz => hn ⟨z, hz⟩))
  exact ⟨z, Subsingleton.elim (α := PrimeSpectrum K) _ _, TopologicalSpace.Opens.mem_iSup.2 ⟨i, hz⟩⟩
end GlobalTheory.KeyPow
