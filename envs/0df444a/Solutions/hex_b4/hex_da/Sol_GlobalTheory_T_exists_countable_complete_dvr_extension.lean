-- Prove2me | solution 1 for GlobalTheory.T.exists_countable_complete_dvr_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:58:23.470043+00:00
-- url     : https://prove2.me/submissions/d6a90bab-f097-4eff-a643-aba0b638a864

import Mathlib
import Definitions.hex_5b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtension
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_43.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtensionStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_SmallDVR_exists_small_cdvr_of_localHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A V : Type) [CommRing A] [IsLocalRing A] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V] (φ : A →+* V), Countable A → IsLocalHom φ → (∃ a ∈ maximalIdeal A, φ a ≠ 0) → ∃ (T : Formalism.L2.Pj.CDVR) (ψ : A →+* T.V), IsLocalHom ψ ∧ RingHom.ker ψ = RingHom.ker φ ∧ Cardinal.mk T.V ≤ Cardinal.continuum := by
  first | exact @GlobalTheory.SmallDVR.exists_small_cdvr_of_localHom | exact GlobalTheory.SmallDVR.exists_small_cdvr_of_localHom | (intros; apply GlobalTheory.SmallDVR.exists_small_cdvr_of_localHom <;> assumption)
end _root_.GlobalTheory.T
