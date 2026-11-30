-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.coord_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:44:30.599619+00:00
-- url     : https://prove2.me/submissions/527794ae-f32a-48a7-b363-5c8a79ef2472

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Theorems.hex_70.hex_f1.Thm_GlobalTheory_GeoActCompare_exists_scale_coprime
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_GeoActCompare_coord_frame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx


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
open GlobalTheory GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain
namespace GlobalTheory.GeoActCompare
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (L : Set (Fin n → GlobalTheory.AdLat.RA F E))
    (hL : ∀ z, z ∈ L ↔ ∀ i, (β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)).1.mulVec
      (fun a => (Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E).toAlgHom.toRingHom (z a)) i ∈
        Formalism.L2.Herm.intAf F E)
    (M : ℕ) (hM : 0 < M) (A : FractionalIdeal (𝓞 E)⁰ E) (hA : A ≠ 0) (N : AddSubgroup (Fin n → GlobalTheory.AdLat.RA F E))
    (hN : N = AddSubgroup.closure {w | ∃ a : E, a ∈ A ∧ ∃ z ∈ L,
      w = fun i => ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] a) * z i})
    (Λ : Submodule (𝓞 E) (Fin n → E)) (hfg : Λ.FG) (hsp : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (hhat : N = GlobalTheory.AdLat.hat F (Λ : Set (Fin n → E)))
    {La : Type} [AddCommGroup La] [Module (𝓞 E) La] (ι : La →ₗ[𝓞 E] (Fin n → E)) (hinj : Function.Injective ι)
    (hran : LinearMap.range ι = Λ) :
    ∃ ρ : La →+ (Fin n → Formalism.L2.Herm.intAf F E),
      (∀ (b : 𝓞 E) (a : La), ρ (b • a) = Formalism.L2.DIV.oToS F E b • ρ a) ∧
      (∀ s : Fin n → Formalism.L2.Herm.intAf F E, ∃ (a : La) (s' : Fin n → Formalism.L2.Herm.intAf F E), s = ρ a + M • s') ∧
      (∀ I J : Ideal (𝓞 E), I * J = Ideal.span {(M : 𝓞 E)} → ∀ a : La, (∀ i, ρ a i ∈ Formalism.L2.DIV.idS F I) →
        a ∈ I • (⊤ : Submodule (𝓞 E) La)) ∧
      ∀ (κ : Matrix (Fin n) (Fin n) (GlobalTheory.AdLat.RA F E)) (y : GL (Fin n) (Formalism.L2.Herm.intAf F E)),
        κ.map (Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E).toAlgHom.toRingHom =
          (Formalism.L2.DIV.frGL β y).1 → ∀ a a' : La,
        (∃ w ∈ N, κ *ᵥ GlobalTheory.AdLat.fv F (ι a) - GlobalTheory.AdLat.fv F (ι a') = M • w) ↔
          ∃ s : Fin n → Formalism.L2.Herm.intAf F E, y.1 *ᵥ ρ a - ρ a' = M • s := by
  obtain ⟨t, a₀, m, ha₀, h1, ht⟩ := exists_scale_coprime A hA M hM
  obtain ⟨p1, p2, -, -⟩ := GlobalTheory.AdLat.hat_rational_points_and_approx F E n Λ hfg hsp
  rw [← hhat, ← hran] at p1 p2
  have hnt : Nontrivial (FiniteAdeleRing (𝓞 F) F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    let v : HeightOneSpectrum (𝓞 F) := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP
      (RingOfIntegers.not_isField F)⟩
    refine ⟨0, 1, fun h => ?_⟩
    have : (0 : v.adicCompletion F) = 1 := congrArg (fun x : FiniteAdeleRing (𝓞 F) F => x v) h
    exact zero_ne_one this
  obtain ⟨ρ, r1, r2, r3, r4⟩ := coord_frame
    (Algebra.TensorProduct.includeRight (R := F) (A := FiniteAdeleRing (𝓞 F) F) (B := E)).toRingHom
    (Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E).toAlgHom.toRingHom
    (Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E).bijective
    (Formalism.L2.Herm.intAf F E) (Formalism.L2.DIV.oToS F E) (fun b => rfl) β L hL M
    (by exact_mod_cast hM.ne') (fun a => a ∈ A)
    (fun b a ha => by rw [← Algebra.smul_def]; exact A.val.smul_mem b ha)
    t a₀ m ha₀ h1 ht N hN ι hinj p1 (p2 M hM)
    (Algebra.TensorProduct.includeRight_injective (algebraMap F (FiniteAdeleRing (𝓞 F) F)).injective)
  exact ⟨ρ, r1, r2, r3, fun κ y hκ a a' => r4 κ y.1 hκ a a'⟩
end GlobalTheory.GeoActCompare
