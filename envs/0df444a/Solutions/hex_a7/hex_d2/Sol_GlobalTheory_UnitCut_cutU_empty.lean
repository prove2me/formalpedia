-- Prove2me | solution 1 for GlobalTheory.UnitCut.cutU_empty
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:48.087913+00:00
-- url     : https://prove2.me/submissions/a4f8de96-dde3-40b5-a391-8f98af1f7c12

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_b7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpenCharacterEqOneOfIntegralUnitOneAtRamified
import Theorems.hex_18.hex_b8.Thm_GlobalTheory_UnitCut_eq_of_afIso
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_UnitCut_afIso_cutU
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_91.hex_14.Thm_GlobalTheory_Mem_Col2_mem_suppAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnitCut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.Mem.Col2 (afIso mem_rInt_iff mem_suppAt_iff)
theorem solution (x : (AfE F E)ˣ) (hx : x ∈ intU F E) : cutU x hx ∅ = 1 := by
  have portHelper (P : HeightOneSpectrum (𝓞 E)) : (1 : FiniteAdeleRing (𝓞 E) E) P = 1 := rfl
  exact eq_of_afIso fun P => by rw [afIso_cutU, Units.val_one, map_one, portHelper]; simp
