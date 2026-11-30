-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.frac_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:53:30.858218+00:00
-- url     : https://prove2.me/submissions/7510b964-7468-4a7a-9f96-0db54f14fea8

import Mathlib
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Definitions.hex_7c.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivationCommutesWithTraceStatement
import Definitions.hex_aa.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidFinPf
import Definitions.hex_7a.hex_7b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_TorusMemFldF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (D : Derivation K R R) :
    ∃ D' : Derivation K (FractionRing R) (FractionRing R),
      ∀ r, D' (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (D r) := by
  let φ : R →+* TrivSqZeroExt (FractionRing R) (FractionRing R) :=
    { toFun := fun r => TrivSqZeroExt.inl (algebraMap R (FractionRing R) r) +
        TrivSqZeroExt.inr (algebraMap R (FractionRing R) (D r))
      map_one' := by ext <;> simp
      map_mul' := fun x y => by
        ext
        · simp
        · simp [D.leibniz, mul_comm, -DualNumber.inr_eq_smul_eps]
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp [-DualNumber.inr_eq_smul_eps] }
  have hu : ∀ s : nonZeroDivisors R, IsUnit (φ s) := fun s =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by
      simpa [φ] using IsLocalization.map_units (FractionRing R) s)
  let Λ : FractionRing R →+* TrivSqZeroExt (FractionRing R) (FractionRing R) := IsLocalization.lift hu
  have hΛ : ∀ r, Λ (algebraMap R (FractionRing R) r) = φ r := fun r => IsLocalization.lift_eq hu r
  have hfst : ∀ x, (Λ x).fst = x := fun x => by
    have : (TrivSqZeroExt.fstHom (FractionRing R) (FractionRing R) (FractionRing R)).toRingHom.comp Λ =
        RingHom.id _ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r => ?_)
      simp [hΛ, φ]
    exact congr($this x)
  have hsnd : ∀ r, (Λ (algebraMap R (FractionRing R) r)).snd = algebraMap R (FractionRing R) (D r) := fun r => by
    rw [hΛ]
    simp [φ, -DualNumber.inr_eq_smul_eps]
  have hmul : ∀ x y, (Λ (x * y)).snd = x • (Λ y).snd + y • (Λ x).snd := fun x y => by
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [mul_comm]
  have hK : ∀ c : K, (Λ (algebraMap K (FractionRing R) c)).snd = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply K R (FractionRing R), hsnd, D.map_algebraMap, map_zero]
  let e : FractionRing R →ₗ[K] FractionRing R :=
    { toFun := fun x => (Λ x).snd
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, hmul, hK, smul_zero, add_zero, algebraMap_smul] }
  exact ⟨Derivation.mk' e fun x y => hmul x y, fun r => hsnd r⟩
end CrystallineSemistableComparison.Pb
