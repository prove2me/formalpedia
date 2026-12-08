-- Prove2me | solution 1 for GlobalTheory.LatStabScalar.om_eq_prod_splitFac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:58:01.856531+00:00
-- url     : https://prove2.me/submissions/10f0d14b-355c-4025-a092-3a73c857ef79

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_37.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevel
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Theorems.hex_3a.hex_25.Thm_GlobalTheory_LatStabScalar_weilLatticeVacuum_placeSet_induction
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.RowVacScalar
noncomputable section
open GlobalTheory GlobalTheory.LatStabScalar
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
variable {D : D7}
namespace GlobalTheory.LatStabScalar
theorem _root_.solution : ∀ {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}, IsWeilDatumO ψ S T χS χT om →
    ∀ {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)},
    IsSelfDualC S ΛS → IsSelfDualC T ΛT →
    ∀ (P : Finset (Pl D.host.E)), (∀ w ∈ P, Formalism.L2.NTheta.IsIdemAt (GlobalTheory.RowVacScalar.idemAt w) w) →
    Set.InjOn (fun w : Pl D.host.E => w.under (𝓞 D.host.F)) (P : Set (Pl D.host.E)) →
    (∀ v : HeightOneSpectrum (𝓞 D.host.F), (∀ w ∈ P, w.under (𝓞 D.host.F) ≠ v) →
      GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χS v ∧ GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χT v) →
    ∀ g ∈ GfC S, ∀ h ∈ GfC T,
    (∀ y, y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt S g).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E))) →
    (∀ y, y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt T h).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E))) →
    ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f →
    IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) f →
    om (g, h) f = (∏ w ∈ P, ((splitFacO χS χT (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) S g)
      (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) T h) : Circle) : ℂ)) • f := by
  intro D ψ S T χS χT om hW ΛS ΛT hΛS hΛT P hP hinj hunr g hg h hh hgk hhk f hf hvac
  exact weilLatticeVacuum_placeSet_induction hW hΛS hΛT hf hvac P hP hinj g hg hgk h hh hhk fun v hv => Or.inl (hunr v hv)
end GlobalTheory.LatStabScalar
