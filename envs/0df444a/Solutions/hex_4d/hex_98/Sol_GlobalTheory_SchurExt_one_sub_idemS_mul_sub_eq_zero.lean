-- Prove2me | solution 1 for GlobalTheory.SchurExt.one_sub_idemS_mul_sub_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:09:12.714489+00:00
-- url     : https://prove2.me/submissions/5ffdb8d9-1092-4b1a-8d6d-7fa1ed782637

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_87.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsOnSupportedAtPlaces
import Theorems.hex_25.hex_0b.Thm_GlobalTheory_SchurExt_one_sub_idemS_mul_eq_zero
import Theorems.hex_19.hex_b6.Thm_GlobalTheory_SchurExt_pLoc_pFin_apply_of_mem_supS
import Theorems.hex_88.hex_f5.Thm_GlobalTheory_SchurExt_pLoc_pFin_one_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]
theorem solution {a : ℕ} {S : Finset (HeightOneSpectrum (𝓞 E))} {g : GA E a}
    (hg : g ∈ GlobalTheory.JSW.supS E a S) (i j : Fin a) :
    (1 - idemS S) * ((g : Matrix (Fin a) (Fin a) (Ad E)) i j - (1 : Matrix (Fin a) (Fin a) (Ad E)) i j) = 0 := by
  exact one_sub_idemS_mul_eq_zero fun w hw => by
    rw [map_sub, map_sub, pLoc_pFin_apply_of_mem_supS hg hw, pLoc_pFin_one_apply, sub_self]
