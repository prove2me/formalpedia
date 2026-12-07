-- Prove2me | solution 2 for GlobalTheory.Ggeo.frobeniusConjugation_conditions_adaptedKernelDatum_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:20.369061+00:00
-- url     : https://prove2.me/submissions/cf70e751-83da-4775-88db-c8fae59108d4

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBasesStatement
import Definitions.hex_0b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtLinAdaptedCoefEqStandardSeriesStatement
import Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_B0StandardSeriesAdmissibleStatement
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CombOfTied
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicArithmetic_OrbitLabellings_LatticePairsOddDegreeIsometric
import Definitions.hex_95.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusConjugationConditionsAdaptedKernelDatum
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_d7.hex_70.Thm_Formalism_G0_LengthLayersP_main
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_1f.Thm_Formalism_G0_TopsWeightFunctionBounds_main
import Theorems.hex_81.hex_d6.Thm_Formalism_G0_WalkSharpP_main
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_0c.hex_ad.Thm_Formalism_MainNotions_DIV_Inh_orbit_admissible_of_split_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_Ggeo_KerComb_comb_of_tied
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_T_atLin_adaptedCoef_eq_standardSeries
import Theorems.hex_48.hex_d8.Thm_GlobalTheory_T_isStandardBasesLatticeAtPlace_of_adapted_bases
import Theorems.hex_7e.hex_81.Thm_P2M_GlobalTheory_T_thetaExpansionRealPlaces_stdSer_of_adm__ce21810d37ee
import Theorems.hex_96.hex_6a.Thm_PI_KerIso_FourSqW_main
import Theorems.hex_8e.hex_e6.Thm_PI_KerTens_W_key
import Theorems.hex_9a.hex_1f.Thm_PI_TwoDivisibility_key
import Theorems.hex_eb.hex_f0.Thm_PI_TwoDivisibility_main
import Theorems.hex_29.hex_a0.Thm_UpperTheory_lattice_pairs_odd_degree_isometric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.Ggeo
namespace GlobalTheory.Ggeo
theorem _root_.solution : Formalism.L2.KerInert.AlgTAll → (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), 5 ≤ p → (IsResidueClassZero D p ∨ IsSg D p) → HostAt B χ p lam) → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : Formalism.L2.Ker.KerEntTied ex), t.Hyp → t.Adapted → 3 ≤ D.host.splitBound → ∀ ep be sg, OrbitPlaces.EvenConditionsAtC (OrbitPlaces.ofKer (nuRowOK D) t.ent ep be sg) Y := by
  intro hAlg hHost D L hT Gi Gl K Y cX ex t hHyp hAd h3 ep be sg
  have main : ∀ u μ (w : D.what₂.places.Pl), LevFree Y u μ w → IsResidueClassZero D (D.what₂.places.resChar w) → ∀ i < D.R.m, ∀ c c',
      ∀ Q : MvPowerSeries (OrbitPlaces.Pl D × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[D.what₂.places.resChar w] → Prop,
      (HostAt t.B t.χ (D.what₂.places.resChar w) (t.ent.lam w) → 5 ≤ D.what₂.places.resChar w →
        ∀ (L : Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin (D.R.N (i + 1)) → D.host.E))
          (P : D.what₂.Tau → Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)
          (P' : D.what₂.Tau → Matrix (Fin (D.R.N (i + 1))) (Fin (D.R.N (i + 1))) D.host.E),
          admitted D (D.R.N i) (D.R.N (i + 1)) L L' → StdBases D (t.ent.lam w) L P → StdBases D (t.ent.lam w) L' P' →
          ∀ G, IsComb D t.B.tor (t.B.eNat t.χ) (t.ent.lam w) L L' G → Q (stdSer D (t.ent.lam w) (fun _ => 1) P P' G)) →
      Q (t.ent.Th u μ w i c c') := by
    intro u μ w hLF' hC i hi c c' Q hQ
    have hprime : (D.what₂.places.resChar w).Prime := Fact.out
    have h5 : 5 ≤ D.what₂.places.resChar w := (DIV.Inh.orbit_admissible_of_split_bound D h3).2 _ hprime hC
    have hAdPl : Formalism.L2.Ker.AdPl D w := Or.inl hC
    obtain ⟨Pm, hB, -, hConj, hTh⟩ := hAd w hAdPl u μ hLF'
    obtain ⟨hAdm, hComb⟩ := GlobalTheory.Ggeo.KerComb.comb_of_tied hAlg D L hT Gi Gl K Y cX ex t hHyp u μ w hLF' i hi c c'
    have hHA := hHost D t.cc t.δ t.B t.χ t.cc_ok t.δ_ok t.χ_ok (D.what₂.places.resChar w) (t.ent.lam w) h5 (Or.inl hC)
    have hS : StdBases D (t.ent.lam w) ((t.O u μ).lat i c).1 (Pm i c) :=
      GlobalTheory.T.isStandardBasesLatticeAtPlace_of_adapted_bases D _ (t.ent.lam w) _ _ _ ((t.O u μ).lat i c).2.1 (fun τ => hB i hi.le c τ)
        (fun τ τ' h => hConj i hi.le c τ τ' h)
    have hS' : StdBases D (t.ent.lam w) ((t.O u μ).lat (i + 1) c').1 (Pm (i + 1) c') :=
      GlobalTheory.T.isStandardBasesLatticeAtPlace_of_adapted_bases D _ (t.ent.lam w) _ _ _ ((t.O u μ).lat (i + 1) c').2.1 (fun τ => hB (i + 1) hi c' τ)
        (fun τ τ' h => hConj (i + 1) hi c' τ τ' h)
    have key := hQ hHA h5 _ _ _ _ hAdm hS hS' _ hComb
    rw [hTh i hi c c', GlobalTheory.T.atLin_adaptedCoef_eq_standardSeries]
    exact key
  refine ⟨fun u μ w hLF hC hP0 i hi _ c c' => ?_, fun u μ w hLF hC i hi _ c c' => ?_⟩
  · exact main u μ w hLF hC i hi c c' (OrbitPlaces.ThetaExpansionRealPlaces D (D.what₂.places.resChar w)) fun hHA h5 =>
      GlobalTheory.T.thetaExpansionRealPlaces_stdSer_of_adm' D t.cc t.δ t.B t.χ (D.what₂.places.resChar w) (t.ent.lam w) hHA h5 hC hP0 _ _
  · have hodd : Odd (nP D (D.what₂.places.resChar w)) := by
      have hs : ¬ IsSg D (D.what₂.places.resChar w) := fun h => by
        have h1 : D.host.cls (D.what₂.places.resChar w) = PrimeClass.inertClass := hC.1
        have h2 : D.host.cls (D.what₂.places.resChar w) = PrimeClass.signal := h
        rw [h1] at h2; cases h2
      unfold nP
      rw [if_neg hs]
      exact hC.2.1
    exact main u μ w hLF hC.1 i hi c c' (OrbitPlaces.EvenConditionsAllReal D (D.what₂.places.resChar w)) fun hHA h5 =>
      UpperTheory.lattice_pairs_odd_degree_isometric D t.cc t.δ t.B t.χ (D.what₂.places.resChar w) (t.ent.lam w) hHA h5 hC.1 hodd _ _
end GlobalTheory.Ggeo
