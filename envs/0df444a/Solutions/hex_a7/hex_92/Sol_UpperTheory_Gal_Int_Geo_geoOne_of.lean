-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.geoOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:24:53.973126+00:00
-- url     : https://prove2.me/submissions/af9f27eb-d106-46b9-9725-33fb7b6c50c0

import Mathlib
import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Definitions.hex_6d.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_SubtractOf
import Definitions.hex_98.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_MapInvMul
import Theorems.hex_f7.hex_b8.Thm_UpperTheory_Gal_Int_Geo_Pack_rep
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open GlobalTheory.GalV (HTower)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (algSat tw)
open UpperTheory.Gal.TP.Sub (Cl unrPol)
open UpperTheory.Gal.crystallineComparison (heckePol rootPol)
open UpperTheory.Gal.Int.Div (CrysAt PhiKilled HTRichEx JumpsOcc VBase)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo
namespace UpperTheory.Gal.Int.Geo
theorem _root_.solution (h : Steps) (hP : PackEx) : GeoOne := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha d hd x hx T hT w₀ v' h0 hv hap h1 S U hU hTy hS hsph hlac
  obtain ⟨⟨P, hP0⟩, hA, hB⟩ := hP E l ι a ha d hd x hx T hT w₀ v' h0 hv hap h1 S U hU hTy hS hsph
  refine ⟨?_, fun w hw hl hs => ?_, fun w hl hk ha0 hav hs => ?_⟩
  · obtain ⟨dd, ρ, hV, -⟩ := P.rep h Ω hv hlac hP0
    exact ⟨dd, ρ, hV⟩
  · obtain ⟨P, h1, h2⟩ := hA w hw hl hs
    obtain ⟨dd, ρ, hV, hE, -⟩ := P.rep h Ω hv hlac h1
    exact ⟨dd, ρ, hV, hE w hl h2⟩
  · obtain ⟨⟨P, h1, h2⟩, P', h1', h2'⟩ := hB w hl hk ha0 hav hs
    obtain ⟨dd, ρ, hV, -, hC, -⟩ := P.rep h Ω hv hlac h1
    obtain ⟨dd', ρ', hV', -, -, hF⟩ := P'.rep h Ω hv hlac h1'
    exact ⟨⟨dd, ρ, hV, hC w hl h2⟩, dd', ρ', hV', hF w hl h2'⟩
end UpperTheory.Gal.Int.Geo
