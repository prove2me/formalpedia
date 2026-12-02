-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.ideleSymbol_apply_eq_of_forall_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:47.740677+00:00
-- url     : https://prove2.me/submissions/c4338fdf-1eb0-4b1f-9709-67334cd8e65b

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Theorems.hex_86.hex_f1.Thm_GroundTheory_Global_RationalSymbol_exists_finprod_eq_prod_mul
import Theorems.hex_f1.hex_12.Thm_GroundTheory_Global_hasFiniteMulSupport_localSymbol
import Theorems.hex_83.hex_de.Thm_GroundTheory_Global_ideleSymbol_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (y : IdeleGroup ℚ) (ζ : L)
    (T : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hT : ∀ v ∉ T, localSymbol L v (finiteProj v y) ζ = ζ) :
    ideleSymbol ℚ L y ζ = (∏ v ∈ T, localSymbol L v (finiteProj v y))
      (infiniteLocalSymbol L default (infiniteProj default y) ζ) := by
  obtain ⟨h, hh, heq⟩ := exists_finprod_eq_prod_mul (MulAction.stabilizer (L ≃ₐ[ℚ] L) ζ)
    (hasFiniteMulSupport_localSymbol L y) T fun v hv ↦ by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact hT v hv
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hh
  rw [ideleSymbol_apply, heq, Fintype.prod_subsingleton _ default, mul_right_comm,
    AlgEquiv.mul_apply, hh, AlgEquiv.mul_apply]
end GroundTheory.Global.RationalSymbol
