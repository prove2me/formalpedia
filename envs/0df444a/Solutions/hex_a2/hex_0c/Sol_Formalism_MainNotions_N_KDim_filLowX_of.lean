-- Prove2me | solution 1 for Formalism.MainNotions.N.KDim.filLowX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:54:26.510157+00:00
-- url     : https://prove2.me/submissions/d75fa10d-fcde-484a-b911-9e398c989eea

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Theorems.hex_d2.hex_16.Thm_Formalism_MainNotions_N_KDim_filLow_of_dR
import Theorems.hex_85.hex_4b.Thm_Formalism_MainNotions_N_KDim_finrank_TrV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KDim
open Formalism.MainNotions.N.KHf
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG Classical
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.KDim
theorem _root_.solution (hFont : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hd : 0 < Fintype.card d) (x' : X') (l : K.Col i dc)
    (hc : ContX i dc r χ x' l) (hcr : CrysX i dc r χ x' l) : FilLowX i dc r χ x' l := by
  have hw := col_over i dc l
  have hF := (hFont (K.plOf i dc (K.colIdx i dc l)) hw (TruncatedSeriesCountingIdentities.CoefExt.self (D := D) (i := i) (hw := hw))).2.2.2
  have hDR := hF (grepX i dc r χ x' l hc) hcr
  letI := evalModO i (R' := R') x'
  haveI := evalTower i (R' := R') x'
  haveI := finDim_TrV (V := EvalSp (D.nd.O i) d R' x') (eK (D.nbr i _ hw))
  exact filLow_of_dR (Br.PD D.loc D.nbr i _ hw) (repX i dc r χ x' (K.colIdx i dc l) hw)
    (by rw [finrank_TrV]; exact hd) hDR
end Formalism.MainNotions.N.KDim
