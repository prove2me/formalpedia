-- Prove2me | solution 1 for GlobalTheory.MtRead.exists_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:57:41.932986+00:00
-- url     : https://prove2.me/submissions/3b48e5fe-736a-4d66-a383-e5d583a3fa18

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodBaseDataWeightEqLiftCoeffModuleWeight
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_11.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapRealSubfieldEqIffEqOrIsConjPlace
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_21.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleWeightDescendsToPolynomialModuleStatement
import Definitions.hex_65.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftWeightInfinitesimalCharacterEqDefiniteParamStatement
import Definitions.hex_c6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueCharacterArtinTameGaloisEqTameValueStatement
import Definitions.hex_2e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharactersTypePlacesEqLocalComponentsStatement
import Definitions.hex_5f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseDataTypeCharacterEqLocalComponentStatement
import Definitions.hex_93.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardFrameKeepsMatricesStatement
import Definitions.hex_7a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameKeepsMatricesMatchesRationalPointsStatement
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeightEmbeddingHarmonicPolynomialsLatticesStatement
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicFormsLevelGroupEqTwistLevelStatement
import Definitions.hex_7b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicLevelCharacterEqTwistLevelCharacterStatement
import Definitions.hex_d6.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadingRealSide
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_MtRead_exists_wtMap
import Theorems.hex_e5.hex_bd.Thm_GlobalTheory_MtRead_levMatch
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_62.hex_57.Thm_GlobalTheory_DictPinCompare_FixesHalf_base
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_5d.hex_79.Thm_GlobalTheory_MtRead_WtEmb_exists_wtMap
import Theorems.hex_8f.hex_ee.Thm_GlobalTheory_MtRead_admissible_twist_of_twisting_character
import Theorems.hex_82.hex_cc.Thm_GlobalTheory_MtRead_read_cell
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_ee.hex_ad.Thm_GlobalTheory_SeriesTie_Setup_Good_isCoefRing_k
import Theorems.hex_c9.hex_32.Thm_GlobalTheory_T_frameKeepsMatrices_matches_rationalPoints
import Theorems.hex_3a.hex_17.Thm_GlobalTheory_TwistGood_tw_good
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.MtRead
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.MtRead
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (cf : CharFrame D) (Rw : RowSide D) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : RatDat D.ntw) (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)) (eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (Bs : SideB D cf Rw low Pq S hL eig θ), TauTrue Bs.exp → CharSide D cf → ValLL0 D cf →
    (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) →
    (∀ v, NG.OverPl (Pq v) v) →
    ∀ (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks]
    [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd),
    R.toLevCh.Is A3.A.μ0 → R.C = cf → GlobalTheory.Mem.R3.Keep (A3 := A3) R.toRealDat F.lv2 cG →
    ∀ (hF : D.host.F = maximalRealSubfield D.host.E) (PV : ∀ j : Fin D.R.m, principalLevelFrame.RowPsi (Vc D j) D.R.nV),
    (∀ j, IdFrame hF (PV j)) → ∀ (ρ : Setup D.ntw), ρ.Good → RealPin R cG ρ → ρ.LevelOf D.nexp →
    (∀ i P, IsSplitPl D.host P → (P ∈ ρ.ch i ↔ P ∈ Set.range Pq)) →
    ∃ rdV : ∀ i (j : Fin D.R.m) b k Q ψ, D.nexp.MtV i ((j : ℕ) + 1) b k Q ψ →ₛₗ[ρ.ek i b k]
        (Bridge.Gf (Vc D j) → PolF D (Wc D j).rank (Vc D j).rank),
      (∀ i j b k Q ψ, TwOK i k Q ψ → Function.Injective (rdV i j b k Q ψ) ∧
        (∀ F ∈ ρ.mt i j b k Q ψ, F ∈ Set.range (rdV i j b k Q ψ)) ∧
        Submodule.span (FractionRing (D.ntw.Ok i k)) {f | rdV i j b k Q ψ f ∈ ρ.mt i j b k Q ψ} = ⊤) ∧
      (∀ i (j : Fin D.R.m) b k Q ψ (hA : NX.AdmTw D i k Q ψ), TwOK i k Q ψ →
        ∃ ω : (Bs.exp.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) hA).W →ₛₗ[ρ.ek i b k] PolF D (Wc D j).rank (Vc D j).rank,
          Function.Injective ω ∧ ∀ f g, rdV i j b k Q ψ f ((finHom _).rangeRestrict ((PV j).ψ g)) =
            ω (((Bs.exp.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) hA).real f).1 g)) := by
  intro hA D cf Rw low Pq S hL eig θ Bs hτ cs hV hspl hPq Γ _ _ Pl0 I0 T A3 Ks _ _ _ R F cG hlev hC hK hF PV hPV ρ hρ hp hlv hch
  have cell : ∀ i (j : Fin D.R.m) b k Q ψ, ∃ r : D.nexp.MtV i ((j : ℕ) + 1) b k Q ψ →ₛₗ[ρ.ek i b k]
      (Bridge.Gf (Vc D j) → PolF D (Wc D j).rank (Vc D j).rank), ∀ hT : TwOK i k Q ψ, (Function.Injective r ∧
        (∀ F ∈ ρ.mt i j b k Q ψ, F ∈ Set.range r) ∧
        Submodule.span (FractionRing (D.ntw.Ok i k)) {f | r f ∈ ρ.mt i j b k Q ψ} = ⊤) ∧
        ∃ ω : (Bs.exp.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) (admissible_twist_of_twisting_character hT)).W →ₛₗ[ρ.ek i b k]
            PolF D (Wc D j).rank (Vc D j).rank, Function.Injective ω ∧ ∀ f g, r f (frameEquiv (PV j) g) =
          ω (((Bs.exp.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) (admissible_twist_of_twisting_character hT)).real f).1 g) := by
    intro i j b k Q ψ
    by_cases hT : TwOK i k Q ψ
    · obtain ⟨hg, ha, -⟩ := GlobalTheory.TwistGood.tw_good D D.nd D.ntw ρ hρ i j b k Q ψ hT
      obtain ⟨ω, hω⟩ := exists_wtMap Bs.exp cs hlev hρ hp i j b k Q ψ (PV j) (hPV j)
        (Bs.exp.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) (admissible_twist_of_twisting_character hT))
      obtain ⟨r, r1, r2, r3, r4⟩ := read_cell (ρ.B i j b) (hρ.base i j b) (ρ.tw i b k Q ψ) (frameEquiv (PV j)) (D.ntw.Ok i k)
        (ρ.ek i b k) (hρ.isCoefRing_k i b k) _ _ _ ω (GlobalTheory.T.frameKeepsMatrices_matches_rationalPoints D _ _ hF (PV j) (hPV j)).1 hω
        (levMatch hA D cf Rw low Pq S hL eig θ Bs hτ hV hspl hPq Γ Pl0 I0 T A3 Ks R F cG hlev hC hK hF PV hPV ρ hρ hp hlv hch
          i j b k Q ψ (admissible_twist_of_twisting_character hT) hT) _ (hρ.classes i j b _ hg ha).reps
        (Bs.exp.mtV i (j.1 + 1) b k Q ψ (by omega) (by omega) (admissible_twist_of_twisting_character hT)).real
      exact ⟨r, fun _ => ⟨⟨r1, r2, r3⟩, ω, hω.1, r4⟩⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose r hr using cell
  exact ⟨r, fun i j b k Q ψ hT => (hr i j b k Q ψ hT).1, fun i j b k Q ψ _ hT => (hr i j b k Q ψ hT).2⟩
end GlobalTheory.MtRead
