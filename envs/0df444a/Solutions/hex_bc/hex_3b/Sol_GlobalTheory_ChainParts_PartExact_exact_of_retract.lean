-- Prove2me | solution 1 for GlobalTheory.ChainParts.PartExact.exact_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T21:57:56.628795+00:00
-- url     : https://prove2.me/submissions/bb2be9a7-3073-4681-a1f3-98830afee5b5

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionFunctorLinearExact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
noncomputable section
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.PartExact
variable {D : Type*} [Category D] [Abelian D] {S T : ShortComplex D} (φ : S ⟶ T) (ψ : T ⟶ S)
namespace GlobalTheory.ChainParts.PartExact
theorem _root_.solution (h : φ ≫ ψ = 𝟙 S) (hT : T.Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology] at hT ⊢
  rw [IsZero.iff_id_eq_zero, ← ShortComplex.homologyMap_id, ← h, ShortComplex.homologyMap_comp,
    hT.eq_zero_of_tgt (ShortComplex.homologyMap φ), zero_comp]
end GlobalTheory.ChainParts.PartExact
