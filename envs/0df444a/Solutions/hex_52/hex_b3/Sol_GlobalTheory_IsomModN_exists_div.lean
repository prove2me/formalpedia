-- Prove2me | solution 1 for GlobalTheory.IsomModN.exists_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:45.689784+00:00
-- url     : https://prove2.me/submissions/f043e7ed-b10b-4db4-83b1-0e968119577e

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
import Theorems.hex_c7.hex_12.Thm_GlobalTheory_SelfDualGenus_mem_iff_forall_mem_locLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.IsomModN
theorem _root_.solution {L : Submodule (𝓞 E) (Fin r → E)} (hL : ReciprocityTheory.MultiplicativeHeights.IsLattice L) {n : ℕ} (hn : 0 < n)
    {x : Fin r → E} (hx : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ u ∈ locLattice v L, vec v x = n • u) :
    ∃ y ∈ L, x = n • y := by
  have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨(n : E)⁻¹ • x, (mem_iff_forall_mem_locLattice hL _).2 fun v => ?_, ?_⟩
  · obtain ⟨u, hu, e⟩ := hx v
    convert hu using 1
    funext i
    have := congrFun e i
    change locEmb v (x i) = n • u i at this
    change locEmb v ((n : E)⁻¹ * x i) = u i
    rw [map_mul, this, nsmul_eq_mul, ← mul_assoc, ← map_natCast (locEmb v), ← map_mul,
      inv_mul_cancel₀ hn', map_one, one_mul]
  · rw [← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hn', one_smul]
end GlobalTheory.IsomModN
