-- Prove2me | solution 1 for KStar.TotallyRealRoots.galImage_le_levelGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:14:58.540354+00:00
-- url     : https://prove2.me/submissions/06cd0d8c-b340-4c1e-ad51-57875a0f8cf8

import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
import Definitions.hex_4e.hex_79.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
import Definitions.hex_41.hex_d8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LevelLift
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Theorems.hex_01.hex_0a.Thm_KStar_TotallyRealRoots_aut_comp_embedding
import Theorems.hex_cd.hex_54.Thm_KStar_TotallyRealRoots_exists_class_of_aut
import Theorems.hex_69.hex_7b.Thm_KStar_TotallyRealRoots_mem_levelGroup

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
    galImage l E ≤ levelGroup l N (fieldSubgroup N K E) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨φ, hφ⟩ := ga_embed E
  obtain ⟨a, ha⟩ := exists_class_of_aut (N := N) g.toRingEquiv
  have : NeZero (l ^ N.factorization l) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  refine mem_levelGroup.2 ⟨a, ?_, ?_⟩
  · refine ⟨(IsCyclotomicExtension.Rat.galEquivZMod N K).symm a, ?_,
      MulEquiv.apply_symm_apply _ _⟩
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    apply φ.injective
    rw [← aut_comp_embedding φ g.toRingEquiv.toRingHom a ha x]
    have := hφ ⟨x, hx⟩
    change φ x = _ at this
    rw [this]
    exact g.commutes _
  · exact (ga_red g _ _ (ga_restrict (Nat.ordProj_dvd N l) g a ha)).symm
end KStar.TotallyRealRoots
