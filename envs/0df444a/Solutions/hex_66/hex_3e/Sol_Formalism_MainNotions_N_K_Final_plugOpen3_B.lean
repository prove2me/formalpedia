-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Final.plugOpen3_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:20:09.837841+00:00
-- url     : https://prove2.me/submissions/3303d5b4-79c0-4fff-9d74-00b3c4486f39

import Definitions.hex_e2.hex_7e.Def_Formalism_AdmissibleDesigns_BKaClause
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Definitions.hex_a3.hex_33.Def_Formalism_AdmissibleDesigns_ColLx
import Definitions.hex_04.hex_08.Def_Formalism_AdmissibleDesigns_UnramifiedInputOfAdmitted
import Definitions.hex_14.hex_7f.Def_Formalism_AdmissibleDesigns_StatementOneBChangedOfOpen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ca.hex_91.Thm_Formalism_MainNotions_N_K_StA_colLx
import Theorems.hex_b7.hex_57.Thm_Formalism_MainNotions_N_K_StA_colUz
import Theorems.hex_4a.hex_1e.Thm_Formalism_MainNotions_N_K_StA_column_unramified_character
import Theorems.hex_1c.hex_6f.Thm_Formalism_MainNotions_N_K_StD_bKa_clause
import Theorems.hex_05.hex_ad.Thm_Formalism_MainNotions_N_K_StD_rowDR_of_fontaine
import Theorems.hex_c8.hex_94.Thm_Formalism_MainNotions_N_K_StD_row_match_from_comparison
import Theorems.hex_78.hex_81.Thm_Formalism_MainNotions_N_K_StD_tie_clause
import Theorems.hex_89.hex_a2.Thm_Formalism_MainNotions_N_K_StD_unrFin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Final
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.RepresentationBoundsCohomology.SF Formalism.MainNotions.N.K.St
attribute [local instance 2000] Topo.fracTopology Topo.rTopology
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
  (hc : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
  (hT : Dd.Top (D.nd.T i) (RepresentationBoundsCohomology.one_le_letterBlockLength D.R))
  (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))).rank = 1)
  (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (cB : ℕ)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.MainNotions.N.K.Final
theorem _root_.solution (hBK : TruncatedSeriesCountingIdentities.admBK i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) (hFont : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i)
    (hDec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (hFin : LargeLevelLemmas.tateH1FinitenessAtPlacesOver i) (hUn : StD.UnrIn i dc) (hN : RepresentationBoundsCohomology.NormAt D.nd r ρ π)
    (bka : LargeLevelLemmas.BlochKatoAnnihilators i) (hG : K.SelfGood i) (hR : TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc lenRow)
    (hRho : RhoOpenA i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk) (hTB : TBOpen i r π dc g0 eB e₁ s Dd hD hc cB)
    (hChi : ChiOpen i r π dc g0 eB e₁ s Dd hD hc) (hLoc1 : FirstLocalConditionOpen i r π dc g0 eB e₁ s Dd hD hc)
    (hRT : StD.RowTieIn i r ρ π dc g0 eB e₁ s Dd hD hc) :
    SelmerInequalityThree i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk lenRow cB :=
  ⟨KFin.κ i dc Dd ρ π, KFin.κz i dc Dd ρ π, KFin.u i dc, KFin.uz i dc Dd.δO, StA.colUz i dc Dd,
    StD.unrFin_of i dc Dd.δO hUn, StA.colLx i r ρ π dc g0 eB e₁ s Dd hD hc hBK hG2 hFont hDec hFin, hRho,
    StD.bKa_clause i r π dc g0 eB e₁ s Dd hD hc bka hG (StD.rowDR_of_fontaine i r ρ π dc g0 eB e₁ s Dd hD hc hFont hG2 hDec hN),
    hTB, hChi, StA.column_unramified_character i dc, hLoc1,
    StD.tie_clause i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk lenRow hG hR (StD.row_match_from_comparison i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk hRT)⟩
end Formalism.MainNotions.N.K.Final
