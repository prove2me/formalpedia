-- Prove2me | solution 1 for GlobalTheory.OverCompare.mem_stabFun_iff_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:08.84403+00:00
-- url     : https://prove2.me/submissions/30c8bd82-118b-45cb-b1e1-3da7f262e507

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
namespace GlobalTheory.OverCompare
theorem _root_.solution {n A S K O : Type} [Fintype n] [DecidableEq n] [CommRing A] [CommRing S]
    [Algebra S A] [CommRing K] [CommRing O] [Algebra O K] (p : A →+* K)
    (Λ : Submodule S (n → A)) (Λ' : Submodule O (n → K))
    (hΛ : ∀ y, y ∈ Λ' ↔ ∃ x ∈ Λ, (fun i => p (x i)) = y)
    {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module O M'] (f₀ : Λ →ₗ[S] M) (f : Λ' →ₗ[O] M') (ε : M ≃+ M')
    (hf : ∀ (x : Λ) (y : Λ'), (∀ i, y.1 i = p (x.1 i)) → f y = ε (f₀ x))
    (g : GL n A) (hg : g ∈ stabGL Λ) (hg' : bc p g ∈ stabGL Λ') :
    g ∈ stabFun Λ f₀ ↔ bc p g ∈ stabFun Λ' f := by
  have hm : ∀ (x : n → A) i, (((bc p g : GL n K) : Matrix n n K) *ᵥ fun j => p (x j)) i =
        p (((g : Matrix n n A) *ᵥ x) i) := fun x i => (RingHom.map_mulVec p _ _ _).symm
  constructor
  · rintro ⟨hg2, h⟩
    refine ⟨hg', fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := (hΛ y).1 y.2
    have e1 := hf ⟨x, hx⟩ y (fun i => (congrFun hxy i).symm)
    have e2 := hf ⟨(g : Matrix n n _) *ᵥ x, (hg2 x).1 hx⟩
      ⟨((bc p g : GL n _) : Matrix n n _) *ᵥ (y : n → _), (hg' y).1 y.2⟩ (fun i => by
        show (((bc p g : GL n _) : Matrix n n _) *ᵥ (y : n → _)) i = p (((g : Matrix n n _) *ᵥ x) i)
        rw [← hxy, hm])
    exact e2.trans ((congrArg ε (h ⟨x, hx⟩)).trans e1.symm)
  · rintro ⟨hg2, h⟩
    refine ⟨hg, fun x => ε.injective ?_⟩
    have hy : (fun i => p (x.1 i)) ∈ Λ' := (hΛ _).2 ⟨x, x.2, rfl⟩
    have e1 := hf x ⟨_, hy⟩ (fun _ => rfl)
    have e2 := hf ⟨(g : Matrix n n _) *ᵥ x.1, (hg x).1 x.2⟩
      ⟨((bc p g : GL n _) : Matrix n n _) *ᵥ (fun i => p (x.1 i)), (hg2 _).1 hy⟩ (fun i => hm _ i)
    exact e2.symm.trans ((h ⟨_, hy⟩).trans e1)
end GlobalTheory.OverCompare
