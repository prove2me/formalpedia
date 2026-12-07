-- Prove2me | solution 1 for UpperTheory.TP.K.locUnit_exists_diff_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:48:33.02112+00:00
-- url     : https://prove2.me/submissions/0a441f6c-6334-481b-a92a-310bdf909bc2

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_ad.hex_b2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLocUnit
import Definitions.hex_8d.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LocUnit
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace UpperTheory.TP.K
theorem _root_.solution (hu : Algebra.Unramified (𝓞 F) (𝓞 E)) {ξ : E} (hξ : ξ ≠ 0) (hσξ : σ ξ = -ξ)
    (w : Ideal (𝓞 E)) (hw : w ≠ ⊤) :
    ∃ x : 𝓞 E, x - RingOfIntegers.mapRingHom (σ : E →+* E) x ∉ w := by
  by_contra hcon
  push Not at hcon
  let s : 𝓞 E →ₐ[𝓞 F] 𝓞 E :=
    { RingOfIntegers.mapRingHom (σ : E →+* E) with
      commutes' := fun r => by
        apply RingOfIntegers.ext
        exact σ.commutes (r : F) }
  have hs : AlgHom.id (𝓞 F) (𝓞 E) = s :=
    Algebra.FormallyUnramified.ext_of_iInf w (Ideal.iInf_pow_eq_bot_of_isDomain w hw)
      (fun x => Ideal.Quotient.eq.2 (hcon x))
  have hx : ∀ x : 𝓞 E, σ (x : E) = x := fun x =>
    (congrArg (fun t : 𝓞 E => (t : E)) (DFunLike.congr_fun hs x)).symm
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 E) ξ
  have h1 : σ ξ = ξ := by
    rw [← hab, map_div₀]
    exact congrArg₂ (· / ·) (hx a) (hx b)
  have h2 : (2 : E) * ξ = 0 := by linear_combination hσξ - h1
  exact hξ ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
end UpperTheory.TP.K
