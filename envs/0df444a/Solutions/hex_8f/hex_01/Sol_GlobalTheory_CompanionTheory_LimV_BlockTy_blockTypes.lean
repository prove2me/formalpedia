-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.BlockTy.blockTypes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:59:00.312468+00:00
-- url     : https://prove2.me/submissions/b30a70db-62bc-4cad-9429-8b00bea363dd

import Mathlib
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
import Definitions.hex_02.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestriction
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Theorems.hex_ac.hex_10.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_finite_sig
import Theorems.hex_22.hex_d1.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_fd_resL
import Theorems.hex_da.hex_a7.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_fd_resR
import Theorems.hex_66.hex_b1.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_blocks
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_44.hex_92.Thm_GlobalTheory_CompanionTheory_CTFin_IwaAd_iwasawa_finite_cosets
import Theorems.hex_41.hex_ab.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_isOpen_levelOne
import Theorems.hex_94.hex_15.Thm_GlobalTheory_CompanionTheory_LimV_SliceR_isOpen_levelTwo
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_d1.hex_2b.Thm_GlobalTheory_HolDS_InU_blocks
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_cf.hex_eb.Thm_GlobalTheory_TameLabels_blocks
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.BlockTy
namespace GlobalTheory.CompanionTheory.LimV.BlockTy
theorem _root_.solution : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.BlockTypes := by
  intro E _ _ _ N W hW
  have hu₁ : ∀ M : ℕ, ∀ a b, M + a = N → M + b = N → a = b := fun M a b h h' => by omega
  have hu₂ : ∀ M : ℕ, ∀ a b, a + M = N → b + M = N → a = b := fun M a b h h' => by omega
  refine ⟨fun M => {W' | ∃ s, ∃ h : M + s = N, W' ∈ ({resL M s (h ▸ W)} : Set (Submodule ℂ (Kinf E M → ℂ)))} ∪
    {W' | ∃ r, ∃ h : r + M = N, W' ∈ ({resR r M (h ▸ W)} : Set (Submodule ℂ (Kinf E M → ℂ)))}, fun M => ⟨?_, ?_⟩,
    fun K hK => ?_⟩
  · exact (finite_sig (hu₁ M) _ fun _ _ => Set.finite_singleton _).union
      (finite_sig (hu₂ M) _ fun _ _ => Set.finite_singleton _)
  · rintro W' (⟨s, h, rfl⟩ | ⟨r, h, rfl⟩)
    · subst h
      exact fd_resL W
    · subst h
      exact fd_resR W
  have key : ∀ (r s : ℕ) (h : r + s = N), ∃ T : Finset (GL (Fin (r + s)) (Af E)), ∀ g : GA E (r + s),
      ∃ (x : BlockIx (r + s) r → Ad E) (m : GA E r × GA E s) (t : GL (Fin (r + s)) (Af E)) (k : Kinf E (r + s))
        (l : GL (Fin (r + s)) (Af E)), t ∈ T ∧ l ∈ (h ▸ K : Subgroup (GL (Fin (r + s)) (Af E))) ∧
        g = unip x * lev (Ad E) r s m * finGL E (r + s) t * infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) l := by
    intro r s h
    subst h
    exact GlobalTheory.CompanionTheory.CTFin.IwaAd.iwasawa_finite_cosets E r s K hK
  have hopen : ∀ (r s : ℕ) (h : r + s = N),
      IsOpen ((h ▸ K : Subgroup (GL (Fin (r + s)) (Af E))) : Set (GL (Fin (r + s)) (Af E))) := by
    intro r s h
    subst h
    exact hK
  choose T hT using key
  refine ⟨fun M => {K' | ∃ s, ∃ h : M + s = N, K' ∈ (fun t => Slice1.levelOne s (h ▸ K) t ⊓ KO E M) '' (T M s h : Set _)} ∪
    {K' | ∃ r, ∃ h : r + M = N, K' ∈ (fun t => SliceR.levelTwo (h ▸ K) t ⊓ KO E M) '' (T r M h : Set _)},
    fun M => ⟨?_, ?_⟩, ?_⟩
  · exact (finite_sig (hu₁ M) _ fun _ _ => (Finset.finite_toSet _).image _).union
      (finite_sig (hu₂ M) _ fun _ _ => (Finset.finite_toSet _).image _)
  · rintro K' (⟨s, h, t, -, rfl⟩ | ⟨r, h, t, -, rfl⟩)
    · rw [Subgroup.coe_inf]
      exact (Slice1.isOpen_levelOne (hopen M s h) t).inter (GroundTheory.Automorphic.AdelicGLn.isOpen_integralFiniteGL E M)
    · rw [Subgroup.coe_inf]
      exact (SliceR.isOpen_levelTwo (hopen r M h) t).inter (GroundTheory.Automorphic.AdelicGLn.isOpen_integralFiniteGL E M)
  · intro r s h V V₁ V₂ z₁ z₂ _ _ _ hty hemb
    have hT' := hT r s h
    subst h
    obtain ⟨t, ht, h₁, h₂⟩ := blocks hT' hty hemb
    exact ⟨⟨_, Or.inl ⟨s, rfl, t, ht, rfl⟩, _, Or.inl ⟨s, rfl, rfl⟩, h₁⟩,
      ⟨_, Or.inr ⟨r, rfl, t, ht, rfl⟩, _, Or.inr ⟨r, rfl, rfl⟩, h₂⟩⟩
end GlobalTheory.CompanionTheory.LimV.BlockTy
