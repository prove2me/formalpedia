-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.EigenSeq.epi_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:51:46.686804+00:00
-- url     : https://prove2.me/submissions/f1cde352-b91a-4e47-94f2-2d614581b82f

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_34.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionOfIso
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
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.EigenSeq
variable {X : Scheme.{0}} {O : Type} [CommRing O] {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
  {κ : Type} {τ : κ → (O →+* k)}
variable [DecidableEq κ] (hτ : IsSplitBy τ)
include hτ
namespace GlobalTheory.CurveRootGeometry.EigenSeq
theorem _root_.solution {F : X.Modules} (ρ : O →+* End F) (j : κ) : Epi (hτ.proj ρ j) :=
  epi_of_epi_fac (hτ.ι_proj ρ j)
end GlobalTheory.CurveRootGeometry.EigenSeq
