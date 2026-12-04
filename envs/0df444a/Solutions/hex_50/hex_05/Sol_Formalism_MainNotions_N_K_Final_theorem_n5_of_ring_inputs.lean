-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Final.theorem_n5_of_ring_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:30:28.623439+00:00
-- url     : https://prove2.me/submissions/78383520-6871-4618-b694-d0a5b7b54355

import Definitions.hex_e2.hex_7e.Def_Formalism_AdmissibleDesigns_BKaClause
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Definitions.hex_a3.hex_33.Def_Formalism_AdmissibleDesigns_ColLx
import Definitions.hex_04.hex_08.Def_Formalism_AdmissibleDesigns_UnramifiedInputOfAdmitted
import Definitions.hex_14.hex_7f.Def_Formalism_AdmissibleDesigns_StatementOneBChangedOfOpen
import Theorems.hex_50.hex_ae.Thm_Formalism_MainNotions_N_K_Final_row_bound_normalized_lattice
import Theorems.hex_ee.hex_7f.Thm_Formalism_MainNotions_N_K_Font_rhoCont_of
import Theorems.hex_ee.hex_52.Thm_Formalism_MainNotions_N_K_H0_theorem_of_display_and_g2
import Theorems.hex_b7.hex_00.Thm_Formalism_MainNotions_N_K_Norm_admG1_rN
import Theorems.hex_e2.hex_6a.Thm_Formalism_MainNotions_N_K_Norm_admG6_rN
import Theorems.hex_cb.hex_c4.Thm_Formalism_MainNotions_N_K_Norm_continuity_normalized
import Theorems.hex_d1.hex_80.Thm_Formalism_MainNotions_N_K_Norm_design_normalized_of_admitted
import Theorems.hex_3d.hex_b6.Thm_Formalism_MainNotions_N_K_Norm_lift_normalized
import Theorems.hex_4b.hex_1f.Thm_Formalism_MainNotions_N_K_Norm_normAt_rN
import Theorems.hex_be.hex_a1.Thm_Formalism_MainNotions_N_K_Norm_rhoCont_of
import Theorems.hex_91.hex_bd.Thm_Formalism_MainNotions_N_K_Norm_row_normalized
import Theorems.hex_72.hex_e1.Thm_Formalism_MainNotions_N_K_St_selmer_inequality_three
import Theorems.hex_8b.hex_dc.Thm_Formalism_MainNotions_N_K_normalized_ring_data
import Theorems.hex_80.hex_3f.Thm_Formalism_MainNotions_N_K_rank_reduction_idempotent_one
import Theorems.hex_b7.hex_3e.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_primHyp_of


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
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.MainNotions.N.K.Final
theorem _root_.solution (g1 : TruncatedSeriesCountingIdentities.admG1 i r) (g2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) (g3 : TruncatedSeriesCountingIdentities.admG3 i r ρ π) (g5x : TruncatedSeriesCountingIdentities.TameGeneratorConditions i)
    (g6 : TruncatedSeriesCountingIdentities.admG6 i r) (ct : TruncatedSeriesCountingIdentities.FamilyContinuous i r) (dcm : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π)
    (a51 : LargeLevelLemmas.adm51 i r ρ π) (hG : K.SelfGood i)
    (hP : OnRing i r ρ π dc lenRow e' cB (fun g0 eB e₁ s Dd _ hD hc hT hrk =>
      SelmerInequalityThree i (Norm.rN i r ρ π) ρ π dc g0 eB e₁ s Dd hD hc hT hrk lenRow cB)) :
    TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc lenRow → TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc e' → EmbeddingTypes.admTB i r π dc cB →
      TruncatedSeriesCountingIdentities.GlobalLatticeIndexTheorem i ρ π dc lenRow e' cB := by
  intro hR hL hTB
  have hR' := Norm.row_normalized i r ρ π dcm dc lenRow hR
  have hL' := Norm.lift_normalized i r ρ π dcm dc e' hL
  have hT' := row_bound_normalized_lattice i r ρ π dc dcm cB hTB
  refine H0.theorem_of_display_and_g2 i r ρ π dc lenRow e' cB (fun _ _ hπ _ _ => ?_) g2 g5x
  have hN := Norm.normAt_rN i r ρ π
  have hG1 := Norm.admG1_rN i r ρ π dcm g1
  obtain ⟨g0, -, ⟨u0, hcyc⟩, eB, e₁, s, hI, hX⟩ := Norm.design_normalized_of_admitted i r ρ π a51 hπ
  obtain ⟨Dd, hD, -, i1, i2, i3, i4, i5, hTop, hK⟩ :=
    normalized_ring_data i (Norm.rN i r ρ π) ρ π hN hG1 g3.2.2 g0 eB e₁ s hI hX
  haveI := i1; haveI := i2; haveI := i3; haveI := i4; haveI := i5
  have hc : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i (Norm.rN i r ρ π) := Norm.continuity_normalized i r ρ π (Norm.rhoCont_of i r ρ π dcm ct) ct
  exact selmer_inequality_three i (Norm.rN i r ρ π) ρ π dc g0 eB e₁ s Dd hD hc hTop (rank_reduction_idempotent_one Dd hI hD) lenRow e' cB hN
    (RepresentationBoundsCohomology.primHyp_of D.nd (Norm.rN i r ρ π) ρ π hN hG1) u0 hcyc hK (Norm.admG6_rN i r ρ π dcm g6) hL' hG
    (hP hR' hL' hT' hπ g0 eB e₁ s Dd hD hc hTop (rank_reduction_idempotent_one Dd hI hD))
end Formalism.MainNotions.N.K.Final
