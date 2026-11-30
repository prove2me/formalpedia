-- Prove2me | solution 1 for GlobalTheory.EtaProduct.etaAll_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:45:54.512881+00:00
-- url     : https://prove2.me/submissions/38be043e-0f0e-448e-ac69-68e1de8f3bf4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_EtaProduct_val_under
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory.Mem.Chr
variable (K : Type) [Field K] [NumberField K] [IsCMField K]
local notation3 "K⁺" => maximalRealSubfield K
variable (hu : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield K)),
  (Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 2 ∨
    ((Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 1 ∧ v.asIdeal.inertiaDegIn (𝓞 K) = 2))
include hu
namespace GlobalTheory.EtaProduct
theorem _root_.solution (b : Kˣ) (a : (K⁺)ˣ)
    (ha : algebraMap K⁺ K (a : K⁺) = b * IsCMField.complexConj K b) : etaAll K a = 1 := by
  change (∏ᶠ v : HeightOneSpectrum (𝓞 K⁺), etaFin (L := K) K⁺ v a) *
    ∏ w : InfinitePlace K⁺, etaInf K⁺ w a = 1
  rw [finprod_eq_one_of_forall_eq_one, Finset.prod_eq_one, one_mul]
  · intro w _
    have h := ComplexEmbedding.lift_algebraMap_apply K w.embedding (a : K⁺)
    rw [ha, map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj] at h
    rw [etaInf, ← h, Complex.ofReal_re, if_neg (not_lt.mpr (Complex.normSq_nonneg _))]
  · intro v
    unfold etaFin
    split_ifs with hc
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
      have hwv : w.under (𝓞 K⁺) = v := (mem_aboveF K v w).mp (hw ▸ Finset.mem_singleton_self w)
      obtain ⟨w', h1, h2, -⟩ := exists_conj K w
      have hw' : w' = w := Finset.mem_singleton.mp (hw ▸ (mem_aboveF K v w').mpr (h1.trans hwv))
      have h3 := val_under K w v hwv (hu v) a
      rw [ha, map_mul, h2, hw', val_eq_exp, val_eq_exp, ← WithZero.exp_add, WithZero.exp_inj] at h3
      exact Even.neg_one_zpow ⟨ordF w b, by omega⟩
    · rfl
end GlobalTheory.EtaProduct
