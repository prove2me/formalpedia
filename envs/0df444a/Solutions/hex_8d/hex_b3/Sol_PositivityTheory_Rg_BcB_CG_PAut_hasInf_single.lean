-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PAut.hasInf_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:57:53.515458+00:00
-- url     : https://prove2.me/submissions/bb8d8606-6e3a-4317-a48e-0607abb04e8d

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
import Theorems.hex_23.hex_4e.Thm_PositivityTheory_Rg_BcB_CG_PAut_isEig_smul
import Theorems.hex_2c.hex_30.Thm_P2M_PositivityTheory_Rg_BcB_CG_PAut_along_smul__95a3155a1c73
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PAut
theorem _root_.solution (hB : BridgeSt) (χ : InfinitePlace E → Inf a) (φ : Sm E a)
    (hφ : ∀ v g, IsEig (χ v) (along v g φ.1)) (τ : E →+* ℂ) :
    HasInfCharGL (Submodule.span ℂ {φ}) τ (mOf χ τ) := by
  classical
  have key := (hB E a (Submodule.span ℂ {φ}) (InfinitePlace.mk τ) (χ (InfinitePlace.mk τ))).1 (by
    intro ψ hψ g
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hψ
    have e : ((c • φ : Sm E a) : GA E a → ℂ) = c • (φ : GA E a → ℂ) := rfl
    rw [e, along_smul']
    exact isEig_smul (hφ _ g) c)
  by_cases h : τ = (InfinitePlace.mk τ).embedding
  · have e : mOf χ τ = Multiset.map (χ (InfinitePlace.mk τ) true) Finset.univ.val := by
      have hd : decide (τ = (InfinitePlace.mk τ).embedding) = true := decide_eq_true h
      unfold mOf
      rw [hd]
    rw [e]
    have k1 := key.1
    rwa [← h] at k1
  · have h2 : (InfinitePlace.mk τ).embedding = ComplexEmbedding.conjugate τ :=
      (InfinitePlace.embedding_mk_eq τ).resolve_left fun e' => h e'.symm
    have h3 : ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ := by
      rw [h2]
      exact star_star τ
    have e : mOf χ τ = Multiset.map (χ (InfinitePlace.mk τ) false) Finset.univ.val := by
      have hd : decide (τ = (InfinitePlace.mk τ).embedding) = false := decide_eq_false h
      unfold mOf
      rw [hd]
    rw [e]
    have k2 := key.2
    rwa [h3] at k2
end PositivityTheory.Rg.BcB.CG.PAut
