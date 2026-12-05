-- Prove2me | solution 1 for GlobalTheory.HeckeAbsArch.continuous_archUnitF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:39.001941+00:00
-- url     : https://prove2.me/submissions/d2cf50d3-1686-47f9-97cf-f74e31b7932f

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Theorems.hex_a0.hex_2e.Thm_GlobalTheory_HeckeAbsArch_continuous_mixed_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeAbsArch
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : Continuous (archUnitF F) := by
  have hp : ∀ s : ℝ, Continuous fun c : ℝ => (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      (fun _ => Real.exp (s * c), fun _ => ((Real.exp (s * c) : ℝ) : ℂ)) := fun s =>
    continuous_mixed_symm.comp ((continuous_pi fun _ => by fun_prop).prodMk (continuous_pi fun _ => by fun_prop))
  rw [Units.continuous_iff]
  constructor
  · refine ((hp 1).prodMk (continuous_const (y := (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))).congr fun c => ?_
    simp only [one_mul]
    rfl
  · refine ((hp (-1)).prodMk (continuous_const (y := (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))).congr fun c => ?_
    simp only [neg_one_mul]
    rfl
