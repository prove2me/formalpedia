-- Prove2me | solution 1 for GlobalTheory.GenericRatSec.val_constUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:07.159866+00:00
-- url     : https://prove2.me/submissions/c73d6a02-631b-4dcf-9fd6-1b4dd54ef161

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fd.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobalFunctionsDvrOpen
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibre
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_84.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullU_res
import Theorems.hex_1a.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_DVR_res_pullU_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_pullU_res
import Theorems.hex_96.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_pullU_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericRatSec
open ReciprocityTheory.ChartRestriction.G.DVR (res_res' pullU_res res_pullU_eq)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {ϖ : O} {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (hϖ : Irreducible ϖ)
namespace GlobalTheory.GenericRatSec
theorem _root_.solution :
    ((constUnit (genericStr f) (unifUnit ϖ hϖ) : Γ(genericFibre f, ⊤)ˣ) : Γ(genericFibre f, ⊤)) =
      (genericι f).appTop.hom (unifOn f ϖ) := by
  show (genericStr f).appTop.hom ((Scheme.ΓSpecIso (.of (FractionRing O))).inv.hom
    (algebraMap O (FractionRing O) ϖ)) = _
  have h1 : (Scheme.ΓSpecIso (.of (FractionRing O))).inv.hom (algebraMap O (FractionRing O) ϖ) =
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))).appTop.hom
        ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ) :=
    congrArg (fun t => t.hom ϖ)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap O (FractionRing O))))
  have h2 := congrArg (fun t => t.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ))
    (pullback.condition (f := f) (g := Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))
  rw [h1]
  exact h2.symm
end GlobalTheory.GenericRatSec
