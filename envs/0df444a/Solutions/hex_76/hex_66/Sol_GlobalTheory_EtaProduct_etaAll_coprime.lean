-- Prove2me | solution 1 for GlobalTheory.EtaProduct.etaAll_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:11:02.577195+00:00
-- url     : https://prove2.me/submissions/8e260d89-5839-4de1-a945-5f4ad6d88d28

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_EtaProduct_prod_etaInf_mul_abs
import Theorems.hex_e3.hex_0d.Thm_GlobalTheory_EtaProduct_finprod_etaFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
variable {F : Type} [Field F] [NumberField F]
variable (L : Type) [Field L] [NumberField L] [Algebra F L]
namespace GlobalTheory.EtaProduct
theorem _root_.solution [IsTotallyReal F] (d : ℕ) (hd : d % 4 = 3)
    (hj : ∀ v : HeightOneSpectrum (𝓞 F), (d : 𝓞 F) ∉ v.asIdeal →
      (if (aboveF (L := L) F v).card = 1 then (-1 : ℤ) else 1) =
        jacobiSym (Ideal.absNorm v.asIdeal : ℕ) d)
    (a : Fˣ) (y : 𝓞 F) (hy : (a : F) = y) (hc : IsCoprime y (d : 𝓞 F))
    (hn : jacobiSym (Algebra.norm ℤ y) d = 1) : etaAll L a = 1 := by
  apply Units.ext
  have h2 := prod_etaInf_mul_abs a
  have hN : Algebra.norm ℚ (a : F) ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  rw [hy, ← Algebra.coe_norm_int] at h2 hN
  change (((∏ᶠ v : HeightOneSpectrum (𝓞 F), etaFin (L := L) F v a) *
    ∏ w : InfinitePlace F, etaInf F w a : ℂˣ) : ℂ) = 1
  rw [Units.val_mul, finprod_etaFin L d hj a y hy hc]
  set N := Algebra.norm ℤ y
  have hN' : N ≠ 0 := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN'
  rcases lt_or_gt_of_ne hN' with h | h
  · rw [abs_of_neg (by exact_mod_cast h)] at h2
    rw [Int.natCast_natAbs, abs_of_neg h, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four hd, hn]
    apply mul_right_cancel₀ hNC
    push_cast at h2 ⊢
    linear_combination h2
  · rw [abs_of_pos (by exact_mod_cast h)] at h2
    rw [Int.natCast_natAbs, abs_of_pos h, hn]
    apply mul_right_cancel₀ hNC
    push_cast at h2 ⊢
    linear_combination h2
end GlobalTheory.EtaProduct
