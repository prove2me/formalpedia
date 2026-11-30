-- Prove2me | solution 1 for GlobalTheory.Ex.UnitNorm.norm_txT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:10.162698+00:00
-- url     : https://prove2.me/submissions/fd9c2b16-9348-4871-9e58-7ea79bf696a4

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Ex_UnitNorm_cubN_mem
import Theorems.hex_4a.hex_e8.Thm_GlobalTheory_Ex_UnitNorm_pow_s_mem
import Theorems.hex_3d.hex_3b.Thm_GlobalTheory_Ex_UnitNorm_s_mem
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Ex_UnitNorm_dbl_mem
import Theorems.hex_d1.hex_ce.Thm_GlobalTheory_Ex_UnitNorm_mulq_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitNorm
variable {C : Type} [NormedField C]
variable (N : NumD C) (hθ : ∀ x y u, N.θ x y u ∈ oneU C) (hσ : ∀ x, N.σ x ∈ oneU C) (hψ : ∀ χ, N.ψ χ ∈ oneU C)
include hθ
include hσ
include hψ
namespace GlobalTheory.Ex.UnitNorm
theorem _root_.solution (hth : ∀ x, ‖N.th x‖ ≤ 1) {m : ℕ} (hm : m ≠ 0) (p : N.QT (m ^ 2)) (χ : N.X) : ‖N.txT m p χ‖ ≤ 1 := by
  have hs := s_mem N hθ hψ (pow_ne_zero 2 hm) p
  have a : N.wQ p / mulq N.θ N.σ m p.1.2.b ∈ oneU C :=
    div_mem (div_mem (mul_mem (hψ _) (mulq_mem N hθ hσ _ _))
      (pow_mem (div_mem (mul_mem (hs _) (cubN_mem N hθ _ _ _ _)) (pow_mem (dbl_mem N hθ hσ _) _)) _))
      (mulq_mem N hθ hσ _ _)
  have b : N.ψ χ * (p.1.2 ^ m).s χ ∈ oneU C := mul_mem (hψ _) (pow_s_mem N hθ m (hs χ))
  rw [NumD.txT, NumD.vt, norm_mul, norm_mul, show ‖_‖ = 1 from a, show ‖_‖ = 1 from b, _root_.one_mul, _root_.one_mul]
  exact hth _
end GlobalTheory.Ex.UnitNorm
