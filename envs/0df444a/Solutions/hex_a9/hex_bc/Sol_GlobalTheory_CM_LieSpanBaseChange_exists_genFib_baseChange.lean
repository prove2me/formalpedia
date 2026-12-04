-- Prove2me | solution 1 for GlobalTheory.CM.LieSpanBaseChange.exists_genFib_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:21.454467+00:00
-- url     : https://prove2.me/submissions/dcb2a46c-e8e5-406f-83f5-28184bf4902e

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticesCmTripleBaseChange
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_9c.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenLatticeImageLeSpanAfterBaseChange
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_5b.hex_bd.Thm_GlobalTheory_CM_GenFib_nonempty_of_baseChange
import Theorems.hex_a0.hex_b8.Thm_GlobalTheory_CM_LieBaseChange_eigLat_eq_span
import Theorems.hex_77.hex_ff.Thm_GlobalTheory_CM_LieBaseChange_isCoord_over
import Theorems.hex_34.hex_61.Thm_GlobalTheory_CM_PAT_exists_of_sabMap
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieSpanBaseChange
open GlobalTheory.CM.LieBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {j : K →+* K'}
namespace GlobalTheory.CM.LieSpanBaseChange
theorem _root_.solution (T : PAT H (Sp (𝓞 K))) (T' : PAT H (Sp (𝓞 K')))
    (m : SABMap T'.t T.t (spMap (RingOfIntegers.mapRingHom j))) (F : GenFib T.pol) :
    ∃ (Q : Out.PolAV (Sp K')) (hd : SmoothOfRelativeDimension F.P₀.g Q.A.hom) (φ' : Q.A.left ⟶ T'.t.G.left)
      (fib : IsPolFibre (algebraMap (𝓞 K') K') T'.pol (withDim Q F.P₀.g hd) φ')
      (v' : Fin F.P₀.g → (epsR K' ⟶ Q.A)) (basis : IsLieBasis v'),
      (∀ τ : 𝓞 E →+* 𝓞 K, (GenFib.mk (withDim Q F.P₀.g hd) φ' fib v' basis : GenFib T'.pol).eigLat T'.t.act
          ((RingOfIntegers.mapRingHom j).comp τ) =
        Submodule.span (𝓞 K') ((fun c i => j (c i)) '' (F.eigLat T.t.act τ : Set (Fin F.P₀.g → K)))) ∧
      ∀ (u : epsR (𝓞 K) ⟶ T.t.G) (c : Fin F.P₀.g → K), F.IsCoord u c → ∀ u' : epsR (𝓞 K') ⟶ T'.t.G,
        IsVecOver (RingOfIntegers.mapRingHom j) m.φ u u' →
        (GenFib.mk (withDim Q F.P₀.g hd) φ' fib v' basis : GenFib T'.pol).IsCoord u' (fun i => j (c i)) := by
  have hL : Out.Laws := GlobalTheory.abelianSchemeLaws_all.1
  have hB : Out.PolBaseChangeSt := hL.polBaseChange
  have hdT : SmoothOfRelativeDimension T.g T'.t.G.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback m.cart.1 T.dim
  have hξ : IsPolFibre (RingOfIntegers.mapRingHom j) T.pol T'.pol m.φ :=
    ⟨H1.dim_unique _ T'.dim hdT (eSec T'.t.G (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (𝓞 K'))), m.cart,
      (PAT.exists_of_sabMap E H _ _ _ T T'.t m).2⟩
  obtain ⟨F'⟩ := GenFib.nonempty_of_baseChange hB K' T'.pol
  have hg : F'.P₀.g = F.P₀.g := F'.fib.1.trans (hξ.1.trans F.fib.1.symm)
  have hd : SmoothOfRelativeDimension F.P₀.g F'.P₀.A.hom := hg ▸ F'.P₀.smoothDim
  have fib : IsPolFibre (algebraMap (𝓞 K') K') T'.pol (withDim F'.P₀ F.P₀.g hd) F'.φ := ⟨hg.symm.trans F'.fib.1, F'.fib.2⟩
  obtain ⟨ψ, hψ, w⟩ := PolFibre.cancel (g := j) F.fib (PolFibre.comp hξ fib)
  haveI := F.P₀.isAb.comm
  haveI := F'.P₀.isAb.comm
  haveI := F.P₀.smoothDim
  obtain ⟨v', basis, hv⟩ := exists_isLieBasis_baseChange K K' j F.P₀.A F'.P₀.A ψ hψ.2.1
    (SmoothOfRelativeDimension.smooth F.P₀.g _) _ F.v F.basis
  refine ⟨F'.P₀, hd, F'.φ, fib, v', basis, fun τ => ?_, fun u c hc u' hu => ?_⟩
  · exact eigLat_eq_span hB hξ hψ.2.1 w hv T.t.act T'.t.act m.act τ
  · exact isCoord_over hξ.2.1 hψ.2.1 w hv hc hu
end GlobalTheory.CM.LieSpanBaseChange
