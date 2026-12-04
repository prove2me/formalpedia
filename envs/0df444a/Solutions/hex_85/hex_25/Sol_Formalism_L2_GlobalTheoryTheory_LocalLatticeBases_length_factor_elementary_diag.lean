-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_factor_elementary_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:16:16.948263+00:00
-- url     : https://prove2.me/submissions/029a8922-2773-4dd0-a94e-46a243b41fcc

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Theorems.hex_50.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_elementary_product_integral
import Theorems.hex_ea.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_elementary_product_inv
import Theorems.hex_3c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_elementary_diag_elementary
import Theorems.hex_c1.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diagonal_update_inv
import Theorems.hex_17.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_det_mem
import Theorems.hex_f2.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_length_diagonal_unit_uniformiser
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (O : Subring ℂ) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
variable {O}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hν : Antitone ν) [IsDiscreteValuationRing O] (hL : bwD_Loc O) (ϖ : O) (hϖ : Irreducible ϖ)
    (ε : Oˣ) (a : ℕ) (j : Fin r) (K₁ K₂ : Matrix (Fin r) (Fin r) ℂ) (h₁ : K₁ ∈ bwA_EO O r) (h₂ : K₂ ∈ bwA_EO O r)
    (hK : K₁.det * K₂.det = 1) (c : ℂ) (hc : c ≠ 0) (η : Oˣ) :
    ∃ N : ℕ, Module.length O (((bwA_span O hn ν).map
          (mvPolynomialRowLinearMap O (K₁ * Matrix.diagonal (Function.update 1 j (((ε : O) * ϖ ^ a : O) : ℂ)⁻¹) * K₂))).map (mvPolynomialScalingMap O c) ⧸
        ((bwA_span O hn ν).map (mvPolynomialScalingMap O (c * ((η : O) : ℂ)))).comap
          (((bwA_span O hn ν).map
            (mvPolynomialRowLinearMap O (K₁ * Matrix.diagonal (Function.update 1 j (((ε : O) * ϖ ^ a : O) : ℂ)⁻¹) * K₂))).map
              (mvPolynomialScalingMap O c)).subtype) = N ∧
      r * N = a * Module.finrank ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) * ∑ b, Formalism.GradedWeylDivisibility.rowNu (r := r) ν b := by
  have hp0 : (((ε : O) * ϖ ^ a : O) : ℂ) ≠ 0 := by
    intro h
    have h' : ((ε : O) * ϖ ^ a : O) = 0 := Subtype.ext h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact ε.ne_zero h''
    · exact hϖ.ne_zero (pow_eq_zero_iff'.1 h'' |>.1)
  obtain ⟨hDD, hDD'⟩ := diagonal_update_inv j _ hp0
  obtain ⟨K₁', h₁', -, e12⟩ :=
    elementary_product_inv hL K₁ h₁ K₂.det (bwD_det_mem (elementary_product_integral K₂ h₂)) hK
  obtain ⟨K₂', h₂', e21, e22⟩ :=
    elementary_product_inv hL K₂ h₂ K₁.det (bwD_det_mem (elementary_product_integral K₁ h₁)) (by rw [mul_comm]; exact hK)
  rw [length_elementary_diag_elementary hn ν K₁ K₂ K₁' K₂' _ _ h₁ h₂ h₁' h₂' e12 e21 e22 hDD hDD' c hc η]
  exact weyl_length_diagonal_unit_uniformiser hn ν hν ℂ O ϖ hϖ ε j a
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
