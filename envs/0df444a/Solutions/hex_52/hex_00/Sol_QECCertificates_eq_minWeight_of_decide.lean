-- Prove2me | solution 1 for QECCertificates.eq_minWeight_of_decide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:22:43.966801+00:00
-- url     : https://prove2.me/submissions/c57db638-4126-42b8-9d5b-e76ade9d1e35

module
public import Definitions.hex_c1.hex_5f.Def_LeanPool_QECCertificates_GF2_Membership
public import Definitions.hex_26.hex_56.Def_LeanPool_QECCertificates_GF2_RankEchelon
public import Definitions.hex_5e.hex_85.Def_LeanPool_QECCertificates_GF2_Witness
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
public import Definitions.hex_43.hex_b6.Def_LeanPool_QECCertificates_GF2_LowerBound
public import Theorems.hex_88.hex_c4.Thm_QECCertificates_lowerHyp_of_lightSet_card_zero
public import Theorems.hex_ea.hex_6c.Thm_QECCertificates_eq_minWeight_of_bounds


set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
namespace QECCertificates
theorem _root_.solution {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin m₂) (Fin n) (ZMod 2))
    {d : ℕ} (hd : d ≤ n) (hlow : (lightSet M₁ M₂ d).card = 0) {E : Vec n}
    (hker : E ∈ LinearMap.ker M₁.toLin') (hnot : E ∉ M₂.certificateRowSpace) (hw : hammingNorm E =
      d) :
    minWeightKernelOutsideRowSpace M₁ M₂ = d :=
  eq_minWeight_of_bounds M₁ M₂ hd hker hnot hw
    (lowerHyp_of_lightSet_card_zero M₁ M₂ hlow)
end QECCertificates
