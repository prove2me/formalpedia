-- Prove2me | solution 1 for GlobalTheory.ConjMult.isAutFunSm_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:24.235493+00:00
-- url     : https://prove2.me/submissions/4ccf9bc8-4d58-46c8-be14-ac058f4c93ac

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunSmStar
import Theorems.hex_8b.hex_e6.Thm_GlobalTheory_ConjMult_Rder_star
import Theorems.hex_06.hex_87.Thm_GlobalTheory_ConjMult_kappa_apply
import Theorems.hex_f4.hex_44.Thm_GlobalTheory_ConjMult_exists_gelf_op
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.ConjMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7} (θ : InfFam D) (V : HSp D)
variable {θ V}
namespace GlobalTheory.ConjMult
theorem _root_.solution {F : GA D V → ℂ} (h : IsAutFunSm θ V F) (hh : F ∈ homFun θ V) : IsAutFunSm θ V (star F) where
  left γ hγ g := congrArg star (h.left γ hγ g)
  level := by
    obtain ⟨U, hU, e⟩ := h.level
    exact ⟨U, hU, fun k hk hf g => congrArg star (e k hk hf g)⟩
  cont := h.cont.star
  smooth k τs Xs hX g := Complex.conjCLE.contDiff.comp (h.smooth k τs Xs hX g)
  zfin := by
    obtain ⟨W, hW, m, s⟩ := h.zfin
    let W₀ : Submodule ℂ (goodFun θ V) := W.comap (goodFun θ V).subtype
    haveI : FiniteDimensional ℂ W₀ :=
      FiniteDimensional.of_injective ((goodFun θ V).subtype.restrict (p := W₀) (q := W) fun _ hx => hx)
        fun x y hxy => by
          have h' := congrArg Subtype.val hxy
          exact Subtype.ext (Subtype.ext h')
    have hfg : (W₀.map (conjG θ V)).FG := Submodule.FG.map _ (Module.Finite.iff_fg.1 inferInstance)
    haveI := Module.Finite.iff_fg.2 hfg
    refine ⟨(W₀.map (conjG θ V)).map (goodFun θ V).subtype, inferInstance,
      ⟨_, ⟨⟨F, h.smooth, hh⟩, m, rfl⟩, rfl⟩, ?_⟩
    rintro τ k _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨c, hc, hg⟩ := exists_gelf_op (θ := θ) (V := V) τ
    have key : ∀ z ∈ Algebra.adjoin ℂ (Set.range c), ∀ f ∈ W₀, z f ∈ W₀ := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; intro f hf; change (c k f).1 ∈ W; rw [← hg]; exact s τ k _ hf
      | algebraMap r => intro f hf; exact W₀.smul_mem r hf
      | add x y _ _ hx hy => intro f hf; exact add_mem (hx f hf) (hy f hf)
      | mul x y _ _ hx hy => intro f hf; exact hx _ (hy f hf)
    refine ⟨_, ⟨_, key _ (hc k) f hf, rfl⟩, ?_⟩
    rw [kappa_apply, conjG_conjG]
    exact (hg k _).symm
  growth := by
    obtain ⟨N, hN⟩ := h.growth
    refine ⟨N, fun l hl x => ?_⟩
    obtain ⟨C, hC⟩ := hN l hl x
    refine ⟨C, fun g hg => ?_⟩
    have e : ∀ l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ),
        l.foldr (fun p f => Rder θ V p.1 p.2 f) (star F) = star (l.foldr (fun p f => Rder θ V p.1 p.2 f) F) := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih => rw [List.foldr_cons, ih, Rder_star, List.foldr_cons]
    rw [e, Pi.star_apply, norm_star]
    exact hC g hg
end GlobalTheory.ConjMult
