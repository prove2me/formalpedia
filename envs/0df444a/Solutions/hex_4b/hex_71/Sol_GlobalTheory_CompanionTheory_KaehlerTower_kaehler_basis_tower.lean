-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KaehlerTower.kaehler_basis_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:00.774659+00:00
-- url     : https://prove2.me/submissions/10fa9f98-5304-4bbc-9b4f-339696e2414f

import Mathlib
import Definitions.hex_4d.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisTower
import Theorems.hex_82.hex_4a.Thm_GlobalTheory_CompanionTheory_KaehlerTower_append_of_shortExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KaehlerTower
namespace GlobalTheory.CompanionTheory.KaehlerTower
theorem _root_.solution : ∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Algebra.FormallySmooth S T] (e m : ℕ) (z : Fin e → S) (w : Fin m → T),
    LinearIndependent S (fun i => KaehlerDifferential.D R S (z i)) →
    Submodule.span S (Set.range fun i => KaehlerDifferential.D R S (z i)) = ⊤ →
    LinearIndependent T (fun i => KaehlerDifferential.D S T (w i)) →
    Submodule.span T (Set.range fun i => KaehlerDifferential.D S T (w i)) = ⊤ →
    LinearIndependent T (fun i => KaehlerDifferential.D R T (Fin.append (fun i => algebraMap S T (z i)) w i)) ∧
    Submodule.span T (Set.range fun i => KaehlerDifferential.D R T (Fin.append (fun i => algebraMap S T (z i)) w i)) = ⊤ := by
  intro R S T _ _ _ _ _ _ _ _ e m z w hz hzs hw hws
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R S T) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T x).mp hx
    have : Subsingleton (Algebra.H1Cotangent S T) :=
      Algebra.FormallySmooth.subsingleton_h1Cotangent
    rw [Subsingleton.elim y 0, map_zero]
  have hex : Function.Exact (KaehlerDifferential.mapBaseChange R S T)
      (KaehlerDifferential.map R S T T) := KaehlerDifferential.exact_mapBaseChange_map R S T
  let b : Module.Basis (Fin e) S (Ω[S⁄R]) := Module.Basis.mk hz hzs.ge
  let bT := Algebra.TensorProduct.basis T b
  have hb : ∀ i, bT i = (1 : T) ⊗ₜ[S] KaehlerDifferential.D R S (z i) := by
    intro i
    simp [bT, b]
  have hmain := append_of_shortExact (KaehlerDifferential.mapBaseChange R S T)
    (KaehlerDifferential.map R S T T) hinj hex (fun i => bT i)
    (fun i => KaehlerDifferential.D R T (w i)) bT.linearIndependent bT.span_eq
    (by simpa [KaehlerDifferential.map_D] using hw)
    (by simpa [KaehlerDifferential.map_D] using hws)
  have hfun : (fun i => KaehlerDifferential.D R T (Fin.append (fun i => algebraMap S T (z i)) w i)) =
      Fin.append (fun i => KaehlerDifferential.mapBaseChange R S T (bT i))
        (fun i => KaehlerDifferential.D R T (w i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [hb, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
    · simp
  rw [hfun]
  exact hmain
end GlobalTheory.CompanionTheory.KaehlerTower
