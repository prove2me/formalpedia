-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_localCochains_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:17:19.838701+00:00
-- url     : https://prove2.me/submissions/4f147ad3-1444-46c2-8ddc-57b27acbae32

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Theorems.hex_13.hex_1d.Thm_GroundTheory_ProfCoh_exists_level_factor
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_31.hex_9b.Thm_GroundTheory_ProfCoh_localUnitsMor_hom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.localUnitsMor_hom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
namespace GroundTheory.ProfCoh
theorem _root_.solution (m : ℕ)
    (x : (cochainsComplex (galUnitsZ (v.adicCompletion K.1)
      (AlgebraicClosure (v.adicCompletion K.1)))).X m) :
    ∃ (p : GLevel K) (y : (cochainsComplex (localLevelRep ι p.1)).X m),
      ((localCochainsInfl ι p.1).f m).hom y = x := by
  have hfac := exists_level_factor ι m (f := ((cochainsComplexι (galUnitsZ
    (v.adicCompletion K.1) (AlgebraicClosure (v.adicCompletion K.1)))).f m).hom x) x.2
  obtain ⟨p, z, hz⟩ := hfac
  refine ⟨p, ⟨fun τ ↦ Additive.ofMul (z τ), IsLocallyConstant.of_discrete _⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι (galUnitsZ (v.adicCompletion K.1)
    (AlgebraicClosure (v.adicCompletion K.1)))).f m)).1 inferInstance
  funext g
  exact congrArg Additive.ofMul (Units.ext ((localUnitsMor_hom_apply ι p.1 _).trans (hz g)))
end GroundTheory.ProfCoh
