-- Prove2me | solution 1 for GlobalTheory.GridWeil.exists_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:12:06.351028+00:00
-- url     : https://prove2.me/submissions/f7a3d117-e1d4-49dc-8b16-cc4f6668c12e

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdeles
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Theorems.hex_85.hex_be.Thm_GlobalTheory_GridWeil_triv_base
import Theorems.hex_f5.hex_6a.Thm_GlobalTheory_GridWeil_attChr_ok
import Theorems.hex_87.hex_96.Thm_GlobalTheory_GridWeil_exists_cartan
import Theorems.hex_e0.hex_30.Thm_GlobalTheory_GridWeil_sigOK_neg
import Theorems.hex_52.hex_61.Thm_GlobalTheory_GridWeil_isSBHalf_cosInd
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_45.hex_95.Thm_GlobalTheory_ChiGrid_colY_isV
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ChiGrid_isCartanInv_neg
import Theorems.hex_91.hex_d3.Thm_GlobalTheory_ChiGrid_isSelfDualC_neg
import Theorems.hex_4d.hex_bb.Thm_GlobalTheory_GridIdem_exists_idempotentSum_auxiliaryPlaces
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_EtaTilde_isEta_res
import Theorems.hex_52.hex_e5.Thm_GlobalTheory_Member_exists_isInfFam_family
import Theorems.hex_13.hex_d5.Thm_GlobalTheory_PlaceModelSum_placeModelExistsSum
import Theorems.hex_0f.hex_14.Thm_GlobalTheory_PlaceVec_exists_isThetaAt
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_VacuumO_vacExists
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridWeil
variable {D : D7}
namespace GlobalTheory.GridWeil
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationUnitaryPair → ∀ (D : D7) (T : Type) (L : LevCh D T) (μ0 : T), L.Is μ0 → ∀ (sc : Consts) (G : GridData L sc) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∃ W : G.Weil, W.ψ = ψ := by
  intro hW D T L μ0 hL sc G ψ hψ
  classical
  obtain ⟨θ, hθ⟩ := GlobalTheory.Member.exists_isInfFam_family D
  have hV : ∀ X : Node, X.InRange D.R.m → (G.V X).SigOK ∧ IsSelfDualC (G.V X) (G.Λ X) := fun X hX => by
    by_cases h0 : ∀ j, X ≠ .grid 0 j
    · exact ⟨(G.isV hX h0).sigOK, (G.isV hX h0).sd⟩
    · push Not at h0
      obtain ⟨j, rfl⟩ := h0
      exact ⟨(GlobalTheory.ChiGrid.colY_isV D T L μ0 hL j hX.2).sigOK, (GlobalTheory.ChiGrid.colY_isV D T L μ0 hL j hX.2).sd⟩
  have h1 : ∀ (X : Node) (τ : D.what₂.Tau), ∃ s P : Matrix (Fin (G.V X).rank) (Fin (G.V X).rank) ℂ, X.InRange D.R.m →
      IsCartanInv (gramAt D (G.V X) τ) s ∧ ∃ ε : Fin (G.V X).rank → Bool,
        Pᴴ * gramAt D (G.V X) τ * P = Formalism.REAL.Jm ε ∧ s * P = P * Formalism.REAL.Jm ε := fun X τ => by
    by_cases hX : X.InRange D.R.m
    · obtain ⟨s, P, h⟩ := exists_cartan (hV X hX).1 τ
      exact ⟨s, P, fun _ => h⟩
    · exact ⟨1, 1, fun h => absurd h hX⟩
  choose s P hs using h1
  have hη := GlobalTheory.Mem.EtaTilde.isEta_res D _ _ hL.eta L.C.isEta
  have hchi : ∀ i, i + 1 ≤ D.R.m → IsHeckeChar D (G.ch.chi (D.R.m - i)) ∧ ∀ a, G.ch.chi (D.R.m - i) (idF D a) = 1 :=
    fun i hi => ⟨(G.ch.chi_eq _ (by omega) (by omega)).1,
      triv_base (G.ch.chi_eq _ (by omega) (by omega)) (G.ch.triv _ (by omega) (by omega))⟩
  have hmu : ∀ t j, j + 1 ≤ D.R.m → IsHeckeChar D (L.mu t (j + 1)) ∧ ∀ a, L.mu t (j + 1) (idF D a) = 1 := fun t j hj => by
    have a1 := hL.mu0 ⟨j, hj⟩
    have a2 := hL.xi t
    refine ⟨⟨a1.1.1.mul a2.1.1, fun x => ?_⟩, fun a => ?_⟩
    · exact (congrArg₂ (· * ·) (a1.1.2 x) (a2.1.2 x)).trans (mul_one _)
    · exact (congrArg₂ (· * ·) (triv_base a1 (L.C.isMu0 _).triv a) (triv_base a2 (hL.xi_triv t) a)).trans (mul_one _)
  have hchr : ∀ p : Pair T, p.InRange D.R.m → IsHeckeChar D (G.chr p) ∧ ∀ a, G.chr p (idF D a) = 1 := by
    rintro (⟨i, j⟩ | ⟨t, i, j⟩ | i | ⟨t, j⟩) hp
    · exact hchi i hp.1
    · exact hmu t j hp.2
    · exact hchi i hp
    · exact hmu t j hp
  have h2 : ∀ p : Pair T, ∃ om : GA D (G.pS p) × GA D (G.pT p) →* Module.End ℂ (WO (G.pS p) (G.pT p) → ℂ),
      p.InRange D.R.m → IsWeilDatumO ψ (G.pS p) (G.pT p) (G.chrS p) (G.chrT p) om := fun p => by
    by_cases hp : p.InRange D.R.m
    · have a1 := attChr_ok (hchr p hp).1 (hchr p hp).2 hL.eta.1 hη
      obtain ⟨om, h⟩ := hW D ψ (G.pS p) (G.pT p) (G.chrS p) (G.chrT p) hψ (a1 _).1 (a1 _).1 (a1 _).2 (a1 _).2
      exact ⟨om, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose om hom using h2
  have r1 : ∀ i, i < D.R.m → (Node.grid (i + 1) 0).InRange D.R.m := fun i hi => ⟨hi, Nat.zero_le _⟩
  have r0 : ∀ i, i < D.R.m → (Node.grid i 0).InRange D.R.m := fun i hi => ⟨hi.le, Nat.zero_le _⟩
  have h3 : ∀ i, ∃ f : WO (G.pS (.chi i 0)) (G.pT (.chi i 0)) → ℂ, i < D.R.m →
      IsVacO ψ θ _ _ (G.cartS s (.chi i 0)) (G.onT s (.chi i 0))
        (G.latS (.chi i 0) : Set _) (G.latT (.chi i 0) : Set _) f := fun i => by
    by_cases hi : i < D.R.m
    · obtain ⟨f, h⟩ := GlobalTheory.VacuumO.vacExists D ψ θ hψ hθ (G.pS (.chi i 0)) (G.pT (.chi i 0)) (G.cartS s (.chi i 0))
        (G.onT s (.chi i 0)) (sigOK_neg (hV _ (r1 i hi)).1) (hV _ (r0 i hi)).1
        (fun τ => isCartanInv_neg (hs _ τ (r1 i hi)).1) (fun τ => (hs _ τ (r0 i hi)).1) _ _
        (isSelfDualC_neg (hV _ (r1 i hi)).2) (hV _ (r0 i hi)).2
      exact ⟨f, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose vac hvac using h3
  obtain ⟨e, he⟩ := GlobalTheory.GridIdem.exists_idempotentSum_auxiliaryPlaces D T L G.pl
  have h4 : ∀ i (κ : G.CosAt i), ∃ f : WO (G.pS (.chi i 0)) (G.pT (.chi i 0)) → ℂ, i < D.R.m →
      IsThetaAt ψ (symplO _ _) (heisO ψ _ _) e
        (latO (G.pS (.chi i 0)) (G.pT (.chi i 0)) (G.latS (.chi i 0) : Set _) (G.latT (.chi i 0) : Set _) fun _ => True) 1
        (vac i) (cosInd e κ) f := fun i κ => by
    by_cases hi : i < D.R.m
    · have dS := isSelfDualC_neg (hV _ (r1 i hi)).2
      have dT := (hV _ (r0 i hi)).2
      have e1 := GlobalTheory.PlaceVec.idemSum_mul_self he
      have e2 := GlobalTheory.PlaceVec.idemSum_infPart he
      obtain ⟨f, h⟩ := GlobalTheory.PlaceVec.exists_isThetaAt hψ dS dT e1 e2
        (GlobalTheory.PlaceModelSum.placeModelExistsSum D ψ hψ _ _ _ _ dS dT _ e he _ (hvac i hi).2.theta (hvac i hi).2.lat).1
        (isSBHalf_cosInd dS dT (G.pl.modul_ne_bot sc) e1 e2 κ)
      exact ⟨f, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose cv hcv using h4
  exact ⟨⟨ψ, hψ, θ, hθ, s, fun X hX τ => (hs X τ hX).1, P, fun X hX τ => (hs X τ hX).2, om, hom, vac, hvac, cv,
    e, he, fun i hi κ => hcv i κ hi⟩, rfl⟩
end GlobalTheory.GridWeil
