-- Prove2me | solution 1 for KKP.positive_two_by_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:32.635029+00:00
-- url     : https://prove2.me/submissions/665060ea-5158-41aa-b68d-6300552c6eac

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (a b c : ℝ) (ha : 0 < a) (hd : 0 ≤ a * b - c ^ 2) :
    (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  · intro x
    have h₁ := sq_nonneg (a * x 0 + c * x 1)
    have h₂ := mul_nonneg hd (sq_nonneg (x 1))
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith
end KKP
