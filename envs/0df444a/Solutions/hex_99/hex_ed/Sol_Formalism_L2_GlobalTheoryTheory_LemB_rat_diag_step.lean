-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.rat_diag_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:33.108433+00:00
-- url     : https://prove2.me/submissions/dcf16efa-fca7-4b7e-b61f-a80cdc8d2161

import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IntSpanLeRat
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_71.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_RatStab
import Theorems.hex_54.hex_40.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_pow_mem
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_b5.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_HU_pow_mem
import Theorems.hex_fc.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_span_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable (D : D7) {N : ℕ} (ν : Fin N → ℕ) (hν : Antitone ν)
include hν
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (j : Fin N) (t : ℂ) (ht : t ∈ ratO D) (ht0 : t ≠ 0) (q : MvPolynomial (Fin N × Fin N) ℂ)
    (hq : q ∈ bwA_span (ratO D) le_rfl ν) :
    Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal (Function.update 1 j t)) q ∈ bwA_span (ratO D) le_rfl ν := by
  obtain ⟨x, rfl⟩ := RingHom.mem_range.1 ht
  have hp : (D.what₂.embLL x)⁻¹ ∈ ratO D := ⟨x⁻¹, map_inv₀ _ _⟩
  have h := bwA_span_diag (ratO D) le_rfl ν hν j.pos j (D.what₂.embLL x)⁻¹ hp (inv_ne_zero ht0) q hq
  rw [inv_inv] at h
  have e : Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal (Function.update 1 j (D.what₂.embLL x))) q =
      (⟨D.what₂.embLL x ^ ν ⟨0, j.pos⟩, pow_mem ht _⟩ : ratO D) •
        ((D.what₂.embLL x)⁻¹ ^ ν ⟨0, j.pos⟩ • Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal (Function.update 1 j (D.what₂.embLL x))) q) := by
    show _ = (D.what₂.embLL x ^ ν ⟨0, j.pos⟩ : ℂ) • ((D.what₂.embLL x)⁻¹ ^ ν ⟨0, j.pos⟩ •
      Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal (Function.update 1 j (D.what₂.embLL x))) q)
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ h
end Formalism.L2.GlobalTheoryTheory.LemB
