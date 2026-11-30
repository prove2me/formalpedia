-- Prove2me | solution 1 for GlobalTheory.Ex.UnitNorm.norm_valF_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:59:24.85055+00:00
-- url     : https://prove2.me/submissions/ef416fbb-f111-4014-a178-733e4c70970f

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
import Theorems.hex_0d.hex_e7.Thm_GlobalTheory_Ex_UnitNorm_exists_valHom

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
variable {C : Type} [NormedField C] {X Y : Scheme.{0}}
namespace GlobalTheory.Ex.UnitNorm
theorem _root_.solution {S : ValuationSubring C} (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) (t : Sp S ⟶ X) (U : X.Opens)
    (ht : ⊤ ≤ t ⁻¹ᵁ U) (a : Γ(X, U)) (ha : IsUnit a) : ‖valF (spMap S.subtype ≫ t) U a‖ = 1 := by
  obtain ⟨g, hg⟩ := exists_valHom S t U ht
  obtain ⟨b, hb⟩ := (ha.map g).exists_right_inv
  rw [hg]
  have h1 := (hS _).1 (g a).2
  have h2 := (hS _).1 b.2
  have h3 : ‖(g a : C)‖ * ‖(b : C)‖ = 1 := by
    rw [← norm_mul]
    have : (g a : C) * b = 1 := congrArg Subtype.val hb
    rw [this, norm_one]
  nlinarith [norm_nonneg (g a : C), norm_nonneg (b : C)]
end GlobalTheory.Ex.UnitNorm
