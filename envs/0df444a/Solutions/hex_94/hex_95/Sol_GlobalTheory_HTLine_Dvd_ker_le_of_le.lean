-- Prove2me | solution 1 for GlobalTheory.HTLine.Dvd.ker_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:10:54.707689+00:00
-- url     : https://prove2.me/submissions/d0c36074-bcd3-4fe4-9d98-aad26953ec92

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_25.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvdStatement
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointOfIntegralPointStatement
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Dvd
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
namespace GlobalTheory.HTLine.Dvd
theorem _root_.solution (P q : Ideal R) [P.IsPrime] [q.IsPrime] (h : q ≤ RingHom.ker (algebraMap R (Localization.AtPrime P))) :
    RingHom.ker (algebraMap R (Localization.AtPrime P)) ≤ q := by
  intro r hr
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ r).1 hr
  refine ((inferInstance : q.IsPrime).mem_or_mem (hc ▸ q.zero_mem)).resolve_left fun hcq => ?_
  have e : algebraMap R (Localization.AtPrime P) c = 0 := h hcq
  have u := IsLocalization.map_units (Localization.AtPrime P) c
  rw [e] at u
  have : Nontrivial (Localization.AtPrime P) := inferInstance
  exact not_isUnit_zero u
end GlobalTheory.HTLine.Dvd
