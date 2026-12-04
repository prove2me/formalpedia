-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.exists_readsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:58:32.44648+00:00
-- url     : https://prove2.me/submissions/c10985e6-e1ba-4492-8ca9-341e0799b8fe

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsLocalRing R] {C : Type} [NormedField C]
omit [IsLocalRing R]
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution (f : R →+* C) (hle : ∀ r, ‖f r‖ ≤ 1) (p : ℕ) : ∃ v : LatticeVal R ℝ, ReadsAt v f p := by
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let S := Localization.AtPrime (RingHom.ker f)
  have hf : ∀ y : (RingHom.ker f).primeCompl, IsUnit (f y) := fun y => Ne.isUnit y.2
  have hk : ∀ y : (RingHom.ker f).primeCompl, IsUnit (algebraMap R (FractionRing R) y) := fun y =>
    (toUnitK y.1 (fun e => y.2 (by rw [e]; exact zero_mem _))).isUnit
  let g : S →+* C := IsLocalization.lift hf
  let i : S →+* FractionRing R := IsLocalization.lift hk
  have hi : Function.Injective i := by
    refine (IsLocalization.lift_injective_iff hk).2 fun x y => ⟨fun e => ?_, fun e => ?_⟩
    · simpa using congrArg (IsLocalization.lift (S := S) hk) e
    · rw [IsFractionRing.injective R (FractionRing R) e]
  let w : Additive Sˣ →+ ℝ := AddMonoidHom.mk' (fun u => -Real.logb p ‖g u.toMul.val‖) fun x y => by
    rw [toMul_add, Units.val_mul, map_mul, norm_mul,
      Real.logb_mul (norm_ne_zero_iff.2 (x.toMul.isUnit.map g).ne_zero)
        (norm_ne_zero_iff.2 (y.toMul.isUnit.map g).ne_zero), neg_add]
  let ι : Additive Sˣ →+ Additive (FractionRing R)ˣ := (Units.map i.toMonoidHom).toAdditive
  have hι : Function.Injective ι := fun x y e =>
    Additive.toMul.injective (Units.map_injective (f := i.toMonoidHom) hi (congrArg Additive.toMul e))
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom ι hι w
  have key : ∀ (r : R) (h0 : r ≠ 0), f r ≠ 0 → v (Additive.ofMul (toUnitK r h0)) = -Real.logb p ‖f r‖ := by
    intro r h0 hr
    have hu : IsUnit (algebraMap R S r) := IsLocalization.map_units S (⟨r, hr⟩ : (RingHom.ker f).primeCompl)
    have e : Additive.ofMul (toUnitK r h0) = ι (Additive.ofMul hu.unit) := by
      refine congrArg Additive.ofMul (Units.ext ?_)
      exact (IsLocalization.lift_eq hk r).symm
    rw [e]
    refine (DFunLike.congr_fun hv _).trans ?_
    change -Real.logb p ‖g (algebraMap R S r)‖ = _
    rw [IsLocalization.lift_eq]
  refine ⟨⟨fun x => v (Additive.ofMul x), fun x y => map_add v _ _, fun u => ?_⟩, key⟩
  have h1 : ‖f u‖ = 1 := by
    have h1 : ‖f u‖ * ‖f (u⁻¹ : Rˣ)‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
    have h2 := hle (u⁻¹ : Rˣ)
    have h3 := hle u
    nlinarith [norm_nonneg (f u), norm_nonneg (f (u⁻¹ : Rˣ))]
  have e : Units.map (algebraMap R (FractionRing R)).toMonoidHom u = toUnitK u.val u.ne_zero := Units.ext rfl
  rw [e, key _ _ (u.isUnit.map f).ne_zero, h1, Real.logb_one, neg_zero]
end GlobalTheory.PeriodFormCompare
