-- Prove2me | solution 1 for SheetDecomposition.ChartForm.exists_point_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:29:40.591351+00:00
-- url     : https://prove2.me/submissions/d5aba8db-4d6c-4611-8a86-b5ec5ddf5e46

import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Theorems.hex_4d.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_aeval_eq_zero_of_ratio
import Theorems.hex_51.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_existsUnique_point
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace SheetDecomposition.ChartForm
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
private theorem valAt_add_volume_equality {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
    {a b : Ω} {r s : R} (ha : ValAt ξ z a r) (hb : ValAt ξ z b s) : ValAt ξ z (a + b) (r + s) := by
  obtain ⟨h, s₁, h₁, h₂⟩ := ha
  obtain ⟨h', s₂, h₃, h₄⟩ := hb
  refine ⟨h, s₁ + s₂, ?_, ?_⟩
  · rw [map_add, h₁]
    exact congrArg (a + ·) h₃
  · exact ((Scheme.stalkClosedPointTo z).hom.map_add s₁ s₂).trans (by rw [h₂, h₄])
private theorem valAt_intCast' {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
    (h : genPt ξ ⤳ centre z) (n : ℤ) : ValAt ξ z (n : Ω) (n : R) :=
  ⟨h, (n : X.presheaf.stalk (centre z)), map_intCast _ n, map_intCast _ n⟩
private theorem coordTie_unit_prod {κ : Type} {x : κ → Ω} (T : CoordTie ℤ ξ x) :
    CoordTie ℤ ξ (fun c' : (k : Unit) → (fun _ : Unit => κ) k =>
      ∏ k, (fun p : (Σ _ : Unit, κ) => x p.2) ⟨k, c' k⟩) := by
  have hx : (fun c' : (k : Unit) → (fun _ : Unit => κ) k =>
      ∏ k, (fun p : (Σ _ : Unit, κ) => x p.2) ⟨k, c' k⟩) = fun c' : Unit → κ => x (c' ()) := by
    funext c'
    simp
  have hin : ∀ (c' : Unit → κ) (p : Cpt ξ),
      InChart ξ (fun c' : Unit → κ => x (c' ())) c' p ↔ InChart ξ x (c' ()) p := by
    intro c' p
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, fun j => h1 (fun _ => j)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, fun c'' => h1 (c'' ())⟩
  have hr : ∀ c' : Unit → κ, (Set.range fun j' : Unit → κ => x (j' ()) / x (c' ())) =
      Set.range fun j => x j / x (c' ()) := by
    intro c'
    ext a
    constructor
    · rintro ⟨j', rfl⟩
      exact ⟨j' (), rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨fun _ => j, rfl⟩
  rw [hx]
  refine ⟨T.gen, fun p => ?_, fun c' hc' => ?_, fun c' hc' a => ?_⟩
  · obtain ⟨c, hc⟩ := T.cover p
    exact ⟨fun _ => c, (hin _ p).2 hc⟩
  · obtain ⟨U, hU, hq⟩ := T.affine (c' ()) hc'
    exact ⟨U, hU, fun q => (hq q).trans (exists_congr fun h => (hin c' ⟨q, h⟩).symm)⟩
  · rw [hr c', T.ring (c' ()) hc' a]
    exact forall_congr' fun p => imp_congr_left (hin c' p).symm
end SheetDecomposition.ChartForm
end
end

set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartForm
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace SheetDecomposition.ChartForm
theorem _root_.solution {κ : Type} {x : κ → Ω} (T : CoordTie ℤ ξ x) (c : κ) (hc : x c ≠ 0)
    (ψ : Algebra.adjoin ℤ (Set.range fun j => x j / x c) →+* ℂ) :
    ∃ z : Spec (CommRingCat.of ℂ) ⟶ X, genPt ξ ⤳ centre z ∧
      ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c), ValAt ξ z (a : Ω) (ψ a) := by
  have T' := coordTie_unit_prod T
  have hgen : ∀ j, x j / x c ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c) :=
    fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  let w : (Σ _ : Unit, κ) → ℂ := fun p => ψ ⟨x p.2 / x c, hgen p.2⟩
  have hw1 : ∀ k : Unit, w ⟨k, c⟩ = 1 := by
    intro k
    have e : (⟨x c / x c, hgen c⟩ : Algebra.adjoin ℤ (Set.range fun j => x j / x c)) = 1 :=
      Subtype.ext (div_self hc)
    simp only [w, e, map_one]
  have hu : ∀ k : Unit, ∃ c' : κ, IsUnit (w ⟨k, c'⟩) := fun k => ⟨c, by rw [hw1 k]; exact isUnit_one⟩
  have hk : ∀ g ∈ mCoordIdeal (fun p : (Σ _ : Unit, κ) => x p.2), aeval w g = 0 :=
    TiePoints.aeval_eq_zero_of_ratio (fun p : (Σ _ : Unit, κ) => x p.2) (fun _ => c) (fun _ => hc) w
      (Algebra.adjoin ℤ (Set.range fun j => x j / x c)).toSubring ψ
      (fun p => ⟨x p.2 / x c, hgen p.2⟩) (fun _ => rfl) (fun p => by rw [hw1, mul_one])
  obtain ⟨z, hz, hzc⟩ := (TiePoints.existsUnique_point T' w hu hk).exists
  have hval : ∀ i, ValAt ξ z (x i / x c) (ψ ⟨x i / x c, hgen i⟩) := by
    intro i
    obtain ⟨r, hr, hwr⟩ := (hzc.2 () c (by rw [hw1]; exact isUnit_one)).2 i
    rw [hw1, mul_one] at hwr
    have e : ψ ⟨x i / x c, hgen i⟩ = r := hwr
    rw [e]
    exact hr
  refine ⟨z, hz, ?_⟩
  rintro ⟨a, ha⟩
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact hval i
  | algebraMap n =>
    have e : (⟨algebraMap ℤ Ω n, Subalgebra.algebraMap_mem _ n⟩ :
        Algebra.adjoin ℤ (Set.range fun j => x j / x c)) = (n : Algebra.adjoin ℤ (Set.range fun j => x j / x c)) :=
      Subtype.ext (by simp)
    rw [e, map_intCast]
    simpa using valAt_intCast' hz n
  | add a b ha hb iha ihb =>
    show ValAt ξ z (a + b) (ψ (⟨a, ha⟩ + ⟨b, hb⟩))
    rw [map_add]
    exact valAt_add_volume_equality iha ihb
  | mul a b ha hb iha ihb =>
    show ValAt ξ z (a * b) (ψ (⟨a, ha⟩ * ⟨b, hb⟩))
    rw [map_mul]
    exact TiePoints.valAt_mul T.gen iha ihb
end SheetDecomposition.ChartForm
