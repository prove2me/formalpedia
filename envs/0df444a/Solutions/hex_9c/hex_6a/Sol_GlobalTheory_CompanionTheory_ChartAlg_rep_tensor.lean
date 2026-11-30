-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.rep_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:10.564199+00:00
-- url     : https://prove2.me/submissions/c5024a4d-ddbe-49fe-8b09-a7066db118bc

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_specMap
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_CompanionTheory_ChartAlg_eq_specMap
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {I : Ideal R} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {V : X.Opens} [Algebra O Γ(X, V)]
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (hstr : algebraMap O Γ(X, V) = strV q V)
    (hκ : ∀ a, κ a = Ideal.Quotient.mk I (algebraMap O R a)) (hV : IsAffineOpen V)
    (y : PtOver X q κ ((R ⊗[O] Γ(X, V)) ⧸
      I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V))))
    (h1 : ∀ r, y.1.1 (Ideal.Quotient.mk I r) = Ideal.Quotient.mk _ (r ⊗ₜ[O] (1 : Γ(X, V))))
    (g : Γ(X, V) →+* (R ⊗[O] Γ(X, V)) ⧸
      I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V)))
    (hg : ∀ f, g f = Ideal.Quotient.mk _ ((1 : R) ⊗ₜ[O] f))
    (h2 : y.1.2 = Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec)
    (B' : CommRingCat.{0}) (y' : PtOver X q κ B') (hy' : ⊤ ≤ y'.1.2 ⁻¹ᵁ V) :
    ∃! φ : (R ⊗[O] Γ(X, V)) ⧸ I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V)) →+* B',
      (ptFun X q κ).map (CommRingCat.ofHom φ) y = y' := by
  let e' : Γ(X, V) →+* B' := GlobalTheory.Cris.evalAt y'.1.2 V hy'
  let ψ' : R ⧸ I →+* B' := y'.1.1
  have hcomp : ∀ a, e' (algebraMap O Γ(X, V) a) = ψ' (κ a) := fun a => by
    rw [hstr]
    exact evalAt_base q κ ψ' y'.1.2 y'.2 hy' a
  letI : Algebra O B' := (ψ'.comp κ).toAlgebra
  let f1 : R →ₐ[O] B' :=
    { ψ'.comp (Ideal.Quotient.mk I) with
      commutes' := fun a => by
        change ψ' (Ideal.Quotient.mk I (algebraMap O R a)) = ψ' (κ a)
        rw [hκ] }
  let f2 : Γ(X, V) →ₐ[O] B' := { e' with commutes' := hcomp }
  let Φ : R ⊗[O] Γ(X, V) →ₐ[O] B' := Algebra.TensorProduct.productMap f1 f2
  have hΦ : ∀ r f, Φ (r ⊗ₜ[O] f) = ψ' (Ideal.Quotient.mk I r) * e' f := fun r f => by
    simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul]
    rfl
  have hJ : ∀ a ∈ I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V)),
      Φ.toRingHom a = 0 := by
    have : I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V)) ≤ RingHom.ker Φ.toRingHom := by
      refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change Φ (x ⊗ₜ[O] 1) = 0
      rw [hΦ, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, zero_mul]
    exact fun a ha => this ha
  let φ := Ideal.Quotient.lift _ Φ.toRingHom hJ
  have hφ : ∀ r f, φ (Ideal.Quotient.mk _ (r ⊗ₜ[O] f)) = ψ' (Ideal.Quotient.mk I r) * e' f := fun r f => by
    rw [Ideal.Quotient.lift_mk]
    exact hΦ r f
  refine ⟨φ, ?_, fun φ₂ h => ?_⟩
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · refine RingHom.ext fun z => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change φ (y.1.1 (Ideal.Quotient.mk I r)) = ψ' (Ideal.Quotient.mk I r)
      rw [h1, hφ, map_one, mul_one]
    · change Spec.map (CommRingCat.ofHom φ) ≫ y.1.2 = y'.1.2
      have e : φ.comp g = e' := RingHom.ext fun f => by
        rw [RingHom.comp_apply, hg, hφ, map_one, map_one, one_mul]
      rw [h2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e]
      exact eq_specMap hV _ hy'
  · have a : φ₂.comp y.1.1 = ψ' := congrArg (fun z => z.1.1) h
    have b : Spec.map (CommRingCat.ofHom φ₂) ≫ y.1.2 = y'.1.2 := congrArg (fun z => z.1.2) h
    have e : e' = φ₂.comp g := by
      refine evalAt_specMap hV (φ₂.comp g) y'.1.2 ?_ hy'
      rw [← b, h2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
    refine TensorProduct.induction_on x (by simp) (fun r f => ?_) (fun u v hu hv => ?_)
    · have t : r ⊗ₜ[O] f = (r ⊗ₜ[O] (1 : Γ(X, V))) * ((1 : R) ⊗ₜ[O] f) := by
        simp
      change φ₂ (Ideal.Quotient.mk _ (r ⊗ₜ[O] f)) = φ (Ideal.Quotient.mk _ (r ⊗ₜ[O] f))
      rw [hφ, t, map_mul, map_mul, ← hg, ← h1]
      change (φ₂.comp y.1.1) _ * (φ₂.comp g) f = _
      rw [a, ← e]
    · simp only [RingHom.comp_apply, map_add] at hu hv ⊢
      rw [hu, hv]
end GlobalTheory.CompanionTheory.ChartAlg
