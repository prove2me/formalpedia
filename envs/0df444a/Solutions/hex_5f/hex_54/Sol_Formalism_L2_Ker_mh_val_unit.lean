-- Prove2me | solution 1 for Formalism.L2.Ker.mh_val_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:15.920572+00:00
-- url     : https://prove2.me/submissions/bb6ff765-f110-4b7e-b205-47dd113ce277

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Ker
theorem _root_.solution {u : E} (h : IsUnit (redP P u)) : P.valuation E u = 1 := by
  haveI := P.isMaximal
  letI := Ideal.Quotient.field P.asIdeal
  unfold redP at h
  split_ifs at h with hex
  · obtain ⟨r', s', hs', hrs', hmk⟩ := hex.choose_spec
    have hc0 : hex.choose ≠ 0 := h.ne_zero
    have hr' : r' ∉ P.asIdeal := by
      intro hr
      apply hc0
      have h6 : Ideal.Quotient.mk P.asIdeal s' * hex.choose = 0 := by
        rw [hmk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rcases mul_eq_zero.mp h6 with h' | h'
      · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h') hs'
      · exact h'
    have hs1 : P.valuation E (algebraMap (𝓞 E) E s') = 1 := (le_antisymm (P.valuation_le_one s') (not_lt.mp (fun h => hs' ((P.valuation_lt_one_iff_mem s').mp h))))
    have hr1 : P.valuation E (algebraMap (𝓞 E) E r') = 1 := (le_antisymm (P.valuation_le_one r') (not_lt.mp (fun h => hr' ((P.valuation_lt_one_iff_mem r').mp h))))
    have h5 := congrArg (P.valuation E) hrs'
    rw [map_mul, hs1, one_mul, hr1] at h5
    exact h5
  · exact absurd h not_isUnit_zero
end Formalism.L2.Ker
