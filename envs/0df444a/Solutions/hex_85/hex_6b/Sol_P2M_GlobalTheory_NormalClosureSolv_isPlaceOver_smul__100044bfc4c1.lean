-- Prove2me | solution 1 for P2M_GlobalTheory_NormalClosureSolv_isPlaceOver_smul__100044bfc4c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:01:36.40094+00:00
-- url     : https://prove2.me/submissions/bb5ec4f9-d7d1-4587-a4d4-018522bbd53e

import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_33.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalCoreLeFixingSubgroupNormalClosure
import Theorems.hex_57.hex_ba.Thm_GlobalTheory_NormalClosureSolv_algebraMap_mem_smul_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
open GlobalTheory GlobalTheory.NormalClosureSolv
open Pointwise
variable {Ω F : Type} [Field Ω] [Field F] [Algebra F Ω]
namespace GlobalTheory.NormalClosureSolv
theorem _root_.solution [NumberField F] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (h : IsPlaceOver A v) (γ : Ω ≃ₐ[F] Ω) : IsPlaceOver (γ • A) v := by
  intro x
  rw [← h x, valuation_lt_one_iff', valuation_lt_one_iff', ← map_inv₀, algebraMap_mem_smul_iff,
    algebraMap_mem_smul_iff, map_inv₀]
end GlobalTheory.NormalClosureSolv
