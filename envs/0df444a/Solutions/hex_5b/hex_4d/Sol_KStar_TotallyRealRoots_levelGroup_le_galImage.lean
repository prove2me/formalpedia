-- Prove2me | solution 1 for KStar.TotallyRealRoots.levelGroup_le_galImage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:59:40.556669+00:00
-- url     : https://prove2.me/submissions/74c3eae4-45fa-488d-b188-8a78df0156f5

import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
import Definitions.hex_4e.hex_79.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
import Definitions.hex_41.hex_d8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LevelLift
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Theorems.hex_01.hex_0a.Thm_KStar_TotallyRealRoots_aut_comp_embedding
import Theorems.hex_50.hex_a5.Thm_KStar_TotallyRealRoots_exists_aut_pow_roots
import Theorems.hex_36.hex_70.Thm_KStar_TotallyRealRoots_exists_lift_level
import Theorems.hex_89.hex_46.Thm_KStar_TotallyRealRoots_isClosed_galImage
import Theorems.hex_69.hex_7b.Thm_KStar_TotallyRealRoots_mem_levelGroup
import Theorems.hex_1f.hex_67.Thm_KStar_TotallyRealRoots_mem_of_isClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
private theorem ga_restrict {Ω : Type*} [Monoid Ω] {m M : ℕ} [NeZero m] [NeZero M] (hm : m ∣ M)
    (f : Ω → Ω) (a : (ZMod M)ˣ) (h : ∀ ζ : Ω, ζ ^ M = 1 → f ζ = ζ ^ (a : ZMod M).val)
    (ζ : Ω) (hζ : ζ ^ m = 1) :
    f ζ = ζ ^ ((ZMod.unitsMap hm a : (ZMod m)ˣ) : ZMod m).val := by
  have hM : ζ ^ M = 1 := by
    obtain ⟨c, rfl⟩ := hm
    rw [pow_mul, hζ, one_pow]
  rw [h ζ hM, ZMod.unitsMap_val, ← ZMod.natCast_val, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]
private theorem ga_red {F : Type*} [Field F] [CharZero F] (g : Gal(AlgebraicClosure F/F)) (n : ℕ)
    (w : (ZMod (l ^ n))ˣ)
    (h : ∀ ζ : AlgebraicClosure F, ζ ^ l ^ n = 1 → g ζ = ζ ^ (w : ZMod (l ^ n)).val) :
    redPow l n (eps l F g) = w := by
  have hen : ∀ i, HasEnoughRootsOfUnity (AlgebraicClosure F) (l ^ i) := fun i => by
    have : NeZero (l ^ i) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have : NeZero ((l ^ i : ℕ) : AlgebraicClosure F) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
    infer_instance
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (l ^ n)
  have h1 : g ζ = ζ ^ (PadicInt.toZModPow n ((eps l F g : ℤ_[l]ˣ) : ℤ_[l])).val :=
    cyclotomicCharacter.spec l
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure F/F) (AlgebraicClosure F) g) ζ
      hζ.pow_eq_one
  rw [h ζ hζ.pow_eq_one] at h1
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨l ^ n, Nat.pos_of_neZero _, hζ.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
  exact Units.ext h1.symm
private theorem ga_embed {K : Type*} [Field K] [NumberField K] (E : IntermediateField ℚ K) :
    ∃ φ : K →+* AlgebraicClosure E, ∀ x : E, φ (x : K) = algebraMap E (AlgebraicClosure E) x := by
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let φ : K →ₐ[E] AlgebraicClosure E := IsAlgClosed.lift
  exact ⟨φ.toRingHom, fun x => φ.commutes x⟩
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
namespace KStar.TotallyRealRoots
theorem _root_.solution (E : IntermediateField ℚ K) :
    levelGroup l N (fieldSubgroup N K E) ≤ galImage l E := by
  intro u hu
  obtain ⟨h, ⟨σ, hσ, rfl⟩, hu⟩ := mem_levelGroup.1 hu
  obtain ⟨φ, hφ⟩ := ga_embed E
  refine mem_of_isClosed isClosed_galImage fun b => ?_
  obtain ⟨a, ha1, ha2⟩ := exists_lift_level _ u hu b
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have : NeZero (N * l ^ b) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure E) := Algebra.IsAlgebraic.trans ℚ E _
  obtain ⟨g, hg⟩ := exists_aut_pow_roots (AlgebraicClosure E) a
  have hN := ga_restrict (Nat.dvd_mul_right N (l ^ b)) g a hg
  have hb := ga_restrict (Nat.dvd_mul_left (l ^ b) N) g a hg
  rw [ha1] at hN
  rw [ha2] at hb
  have hfix : ∀ x : E, g.toRingEquiv (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) x := fun x => by
    have h1 := aut_comp_embedding φ g.toRingEquiv.toRingHom _ hN (x : K)
    have h2 : (IsCyclotomicExtension.Rat.galEquivZMod N K).symm
        ((IsCyclotomicExtension.Rat.galEquivZMod N K).toMonoidHom σ) = σ :=
      MulEquiv.symm_apply_apply _ _
    rw [h2, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2, hφ] at h1
    exact h1
  let g' : Gal(AlgebraicClosure E/E) := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) hfix
  exact ⟨eps l E g', ⟨g', rfl⟩, ga_red g' b _ hb⟩
end KStar.TotallyRealRoots
