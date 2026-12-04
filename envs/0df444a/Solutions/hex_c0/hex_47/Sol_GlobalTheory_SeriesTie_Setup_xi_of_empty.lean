-- Prove2me | solution 1 for GlobalTheory.SeriesTie.Setup.xi_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:56:24.485654+00:00
-- url     : https://prove2.me/submissions/bade7da2-d4fd-439a-9e8d-04b8eef62c99

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_09.hex_43.Thm_GlobalTheory_ExportSeries_Base_xiCoef_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
attribute [instance] Setup.finCl
open GlobalTheory.SeriesTie.Setup
variable (ρ : Setup X) (i : X.Tw) (j : Fin D.R.m) (b : Bool)
namespace GlobalTheory.SeriesTie.Setup
theorem _root_.solution (Y : NExp D.R D.host D.what₂ D.LL0 N X) {Q : Finset (Pl D.host.E)} {M : ℕ}
    (hQ : half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M) = ∅) (h : GA D (Vc D j)) (P : PolF D (Wc D j).rank (Vc D j).rank) (a) :
    ρ.xi i j b Y Q M h P a = ρ.theta i j b h P := by
  have key : ∀ (Q' : Finset (Pl D.host.E)) (u : UnivTwist D (ZMod (X.l i ^ M))) Φ (a : ↥Q' → ZMod (X.l i ^ M)), Q' = ∅ →
      (ρ.B i j b).xiCoef (ρ.om i j b 1) u Q' Φ h P a = ρ.theta i j b h P := by
    rintro _ u Φ a rfl
    exact Base.xiCoef_empty _ _ _ _ _ _ _
  exact key _ _ _ _ hQ
end GlobalTheory.SeriesTie.Setup
