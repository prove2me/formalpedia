-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.length_le_length_localized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:20:32.207376+00:00
-- url     : https://prove2.me/submissions/4adb324f-4af7-4421-b8ab-1d967b909fd5

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_b7.hex_1e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_locToCompl_algebraMap
import Theorems.hex_b0.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_irreducible_locToCompl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_26.Thm_Formalism_MainNotions_Gaps_T0_length_le_of_semilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {Q Q' : Type} [AddCommGroup Q] [Module R Q] [AddCommGroup Q']
    [Module (v.adicCompletionIntegers K) Q'] (g : Q →ₛₗ[algebraMap R (v.adicCompletionIntegers K)] Q')
    (hg : Submodule.span (v.adicCompletionIntegers K) (Set.range g) = ⊤) :
    Module.length (v.adicCompletionIntegers K) Q' ≤
      Module.length (Localization.AtPrime v.asIdeal) (LocalizedModule v.asIdeal.primeCompl Q) := by
  have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _
  let : Algebra (Localization.AtPrime v.asIdeal) (v.adicCompletionIntegers K) := (locToCompl K v).toAlgebra
  obtain ⟨ϖ, hϖ, hϖ'⟩ := exists_irreducible_locToCompl K v
  let mR : Module R Q' := Module.compHom Q' (algebraMap R (v.adicCompletionIntegers K))
  let mL : Module (Localization.AtPrime v.asIdeal) Q' := Module.compHom Q' (locToCompl K v)
  have : IsScalarTower R (Localization.AtPrime v.asIdeal) Q' := ⟨fun a b x => by
    show locToCompl K v (a • b) • x = algebraMap R (v.adicCompletionIntegers K) a • (locToCompl K v b • x)
    rw [Algebra.smul_def, map_mul, locToCompl_algebraMap, mul_smul]⟩
  let gR : Q →ₗ[R] Q' := { toFun := g, map_add' := g.map_add, map_smul' := fun a x => g.map_smulₛₗ a x }
  have hu : ∀ s : v.asIdeal.primeCompl, IsUnit (algebraMap R (Module.End R Q') s) := by
    intro s
    rw [Module.End.isUnit_iff]
    obtain ⟨u, hu⟩ := (isUnit_algebraMap_int_iff K v s).2 s.2
    have : ⇑(algebraMap R (Module.End R Q') s) = fun x => u • x := by
      funext x
      show algebraMap R (v.adicCompletionIntegers K) (s : R) • x = u • x
      rw [← hu]; rfl
    rw [this]
    exact MulAction.bijective u
  let l := LinearMap.extendScalarsOfIsLocalization v.asIdeal.primeCompl (Localization.AtPrime v.asIdeal)
    (LocalizedModule.lift v.asIdeal.primeCompl gR hu)
  let g' : LocalizedModule v.asIdeal.primeCompl Q →ₛₗ[algebraMap (Localization.AtPrime v.asIdeal)
      (v.adicCompletionIntegers K)] Q' :=
    { toFun := l, map_add' := l.map_add, map_smul' := fun a x => l.map_smul a x }
  refine T0.length_le_of_semilinear ϖ hϖ hϖ' g' ?_
  rw [eq_top_iff, ← hg]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨LocalizedModule.mkLinearMap _ _ x, LinearMap.congr_fun (LocalizedModule.lift_comp _ gR hu) x⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
