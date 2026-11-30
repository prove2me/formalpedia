-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.LowDict.exists_quot_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:41:22.386328+00:00
-- url     : https://prove2.me/submissions/18c9117a-9622-4b12-bfd0-3ce43e0db7cd

import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_95.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeCocyclesLiftToNerve
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.LowDict
namespace GlobalTheory.CompanionTheory.HopfC.LowDict
theorem _root_.solution {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (K : Submodule R M) (Z : Submodule R N) (hK : ∀ x, x ∈ K ↔ e x ∈ Z)
    (BK : Submodule R K) (BZ' : Submodule R Z)
    (hB : ∀ (x : K) (f : Z), e x.1 = f.1 → (x ∈ BK ↔ f ∈ BZ')) :
    ∃ u : (Z ⧸ BZ') ≃ₗ[R] (K ⧸ BK),
      (∀ (f : Z) (x : K), e x.1 = f.1 → u (BZ'.mkQ f) = BK.mkQ x) ∧ ∀ f : Z, ∃ x : K, e x.1 = f.1 := by
  have hmap : K.map (e : M →ₗ[R] N) = Z := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hK x).1 hx
    · intro hy
      exact ⟨e.symm y, (hK _).2 (by simpa using hy), by simp⟩
  let v : K ≃ₗ[R] Z := e.ofSubmodules K Z hmap
  have hv : ∀ x : K, (v x).1 = e x.1 := fun _ ↦ rfl
  have hq : BZ'.map (v.symm : Z →ₗ[R] K) = BK := by
    ext x
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine (hB _ f ?_).2 hf
      rw [← hv]
      simp
    · intro hx
      exact ⟨v x, (hB x (v x) (hv x).symm).1 hx, by simp⟩
  refine ⟨Submodule.Quotient.equiv BZ' BK v.symm hq, fun f x h ↦ ?_, fun f ↦ ⟨v.symm f, ?_⟩⟩
  · have hx : v.symm f = x := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext h.symm
    rw [← hx]
    rfl
  · rw [← hv]
    simp
end GlobalTheory.CompanionTheory.HopfC.LowDict
