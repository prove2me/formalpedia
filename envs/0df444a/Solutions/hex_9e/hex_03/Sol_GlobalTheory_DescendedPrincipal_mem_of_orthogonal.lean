-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.mem_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:41:13.954816+00:00
-- url     : https://prove2.me/submissions/a751f2b7-fa75-43dd-812b-c1be50cf55e9

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution {G k : Type} [CommGroup G] [Finite G] [Field k] [IsAlgClosed k] [CharZero k]
    (e : G →* G →* kˣ) (he : ∀ x, (∀ y, e x y = 1) → x = 1) (C : Subgroup G)
    (hC : Nat.card G = Nat.card C * Nat.card C) (iso : ∀ c ∈ C, ∀ c' ∈ C, e c c' = 1)
    {x : G} (hx : ∀ c ∈ C, e x c = 1) : x ∈ C := by
  let D : Subgroup G := ⨅ c : C, (e.flip c).ker
  have mem : ∀ d, d ∈ D ↔ ∀ c ∈ C, e d c = 1 := fun d => by simp [D, Subgroup.mem_iInf]
  have hCD : C ≤ D := fun c hc => (mem c).2 (iso c hc)
  let f : D → (G ⧸ C →* kˣ) := fun d => QuotientGroup.lift C (e d) ((mem d).1 d.2)
  have hf : Function.Injective f := fun d d' h => Subtype.ext (by
    refine mul_inv_eq_one.1 (he _ fun y => ?_)
    have : e d y = e d' y := DFunLike.congr_fun h (y : G ⧸ C)
    rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, this, mul_inv_cancel])
  have : NeZero (Monoid.exponent (G ⧸ C) : k) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have h₁ : Nat.card (G ⧸ C →* kˣ) = Nat.card (G ⧸ C) := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _
  have h₂ : Nat.card (G ⧸ C) = Nat.card C :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos ((Subgroup.card_eq_card_quotient_mul_card_subgroup C).symm.trans hC)
  have : Finite (G ⧸ C →* kˣ) := Nat.finite_of_card_ne_zero (by rw [h₁]; exact Nat.card_pos.ne')
  have h₃ : Nat.card D ≤ Nat.card C := (Nat.card_le_card_of_injective f hf).trans (h₁.trans h₂).le
  rw [Subgroup.eq_of_le_of_card_ge hCD h₃]
  exact (mem x).2 hx
end GlobalTheory.DescendedPrincipal
