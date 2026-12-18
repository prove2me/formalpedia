-- Prove2me | solution 1 for GlobalTheory.ClosedFibre.cst_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:59:31.942054+00:00
-- url     : https://prove2.me/submissions/859b4974-257a-477a-aae6-6b8d9d71464b

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_0a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermRatioAgreeSelf
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionAppLESurjectiveAndKer
import Definitions.hex_e3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioGenerationModMaxIdealOfClosedFibre
import Theorems.hex_9c.hex_4f.Thm_GlobalTheory_ClosedFibre_cst_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ClosedFibre
variable (R : Type) [CommRing R] (I : Ideal R)
namespace GlobalTheory.ClosedFibre
theorem _root_.solution (e : ℕ) (G : Over (Spec (CommRingCat.of R)))
    (V : (thickObj R I e G).left.Opens) (a : R) (ha : a ∈ I ^ (e + 1)) :
    GlobalTheory.AbLaw.cst ((fstG I e G).left ≫ G.hom) V a = 0 := by
  rw [cst_fst, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
end GlobalTheory.ClosedFibre
