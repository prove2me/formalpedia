-- Prove2me | solution 1 for GlobalTheory.EtProj.Generic.exists_X_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:57:39.295912+00:00
-- url     : https://prove2.me/submissions/c5fbf8e3-0db0-48e7-886c-71821a3b3160

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ad.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCotangentBasis
import Definitions.hex_5b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapBasicOpen
import Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioLinear
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGenericForms
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR GlobalTheory.PD
set_option autoImplicit false
noncomputable section
open TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.EtProj GlobalTheory.EtProj.Generic
variable {N : ℕ}
namespace GlobalTheory.EtProj.Generic
theorem _root_.solution (z : PSpace ℂ N) :
    ∃ l, (MvPolynomial.X l : MvPolynomial (Fin (N + 1)) ℂ) ∉ z.asHomogeneousIdeal.toIdeal := by
  by_contra h
  push_neg at h
  have hle : Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)) ≤
      z.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact h l
  apply ProjectiveSpectrum.not_irrelevant_le z
  intro x hx
  exact hle (ProjSpace.irrelevant_le_span_X ℂ N hx)
end GlobalTheory.EtProj.Generic
