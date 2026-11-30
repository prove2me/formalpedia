-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.sum_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:44:37.641489+00:00
-- url     : https://prove2.me/submissions/f6e2ec80-f31f-40ca-aa3f-85849e1afa9e

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_17.hex_2c.Thm_GlobalTheory_KZ_HeckeComm_act_Gam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] {ι : Type} [Fintype ι]
    (L R : ι → M₂) (hR : ∀ i, 0 < (R i).det)
    (hdis : ∀ i j (h : SL(2, ℤ)), (h : M₂) * L i = L j → i = j)
    (hex : ∀ i, ∃ j, ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ L i = (g : M₂) * R j)
    (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    ∑ i, X.act l (L i) b = ∑ i, X.act l (R i) b := by
  choose f g hg he using hex
  have hf : Function.Injective f := by
    intro i j hij
    apply hdis i j (g j * (g i)⁻¹)
    rw [he i, he j, hij, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  calc ∑ i, X.act l (L i) b = ∑ i, X.act l (R (f i)) b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [he i, act_Gam X N l b hb (g i) (hg i) _ (hR _)]
    _ = ∑ i, X.act l (R i) b := Equiv.sum_comp (Equiv.ofBijective f hbij) (fun i => X.act l (R i) b)
end GlobalTheory.KZ.HeckeComm
