-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.QuotDeg.proj_eigenMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:46.748487+00:00
-- url     : https://prove2.me/submissions/ef4b91a4-2cda-4c26-9cb8-554a68834228

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_08.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubDegsFreeModuleNonpos
import Theorems.hex_25.hex_60.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_tensorAct_comm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.QuotDeg
open GlobalTheory.QCoh (IsFiniteQC)
open scoped TensorProduct
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)]
namespace GlobalTheory.CurveRootGeometry.QuotDeg
theorem _root_.solution {O ι : Type} [CommRing O] [DecidableEq ι] {τ : ι → (O →+* k)} (hτ : IsSplitBy τ)
    {F F' : C.Modules} {ρ : O →+* End F} {ρ' : O →+* End F'} {φ : F ⟶ F'} (h : IsEquivariant ρ ρ' φ)
    (j : ι) : hτ.proj ρ j ≫ eigenMap (scal C (τ j)) h = φ ≫ hτ.proj ρ' j := by
  rw [← cancel_mono (eigenι ρ' (scal C (τ j))), Category.assoc, eigenMap_ι, ← Category.assoc,
    IsSplitBy.proj_ι, Category.assoc, IsSplitBy.proj_ι, tensorAct_comm h]
end GlobalTheory.CurveRootGeometry.QuotDeg
