-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.Cover.isGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:28.78223+00:00
-- url     : https://prove2.me/submissions/423c8cc4-bb0e-4856-87f0-4d78cdd4c19d

import Mathlib
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_51.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IsGrRefl
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois)
open GlobalTheory.HodgeCoh (hodgeH hodgeTrace hodgePull)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo
variable {k : Type} [Field k] {L : Type} [Field L]
attribute [instance] Cover.grp Cover.fin
variable {H : HTower k} {θ : H.Γ → L} {O : Type} [CommRing O] [Algebra O k]
namespace UpperTheory.Gal.Int.Geo
namespace Cover
theorem _root_.solution (C : Cover H θ O) (h : C.Onto) : IsGalois (pullback.lift C.π H.q C.ov) C.Δ C.a :=
  ⟨C.finπ, C.etπ, h, C.one, C.mul, C.spl⟩
end Cover
end UpperTheory.Gal.Int.Geo
