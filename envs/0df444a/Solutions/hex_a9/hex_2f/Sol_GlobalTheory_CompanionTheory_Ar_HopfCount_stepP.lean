-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HopfCount.stepP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:38:34.480099+00:00
-- url     : https://prove2.me/submissions/ecd2dfd3-e192-4590-b9d1-92efd868ea7d

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_72.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElementStatement
import Definitions.hex_15.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnitStatement
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRankStatement
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Definitions.hex_41.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndepStatement
import Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
import Theorems.hex_ac.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_key
import Theorems.hex_f3.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_isHopfIdeal_span
import Theorems.hex_a7.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_isCocomm_quot
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f5.hex_91.Thm_GlobalTheory_IsPrimitiveElem_counit_eq_zero
import Theorems.hex_40.hex_28.Thm_GlobalTheory_T_frobenius_stable_subspace_element


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
theorem _root_.solution (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (A : Type) [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]
    (IH : ∀ (B : Type) [CommRing B] [HopfAlgebra k B] [Coalgebra.IsCocomm k B] [Module.Finite k B],
      Module.finrank k B < Module.finrank k A →
      ∀ (P : Submodule k B) (W : Submodule k (B →ₗ[k] k)),
      (∀ f ∈ P, Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : B) + (1 : B) ⊗ₜ[k] f) →
      (∀ v ∈ W, ∀ f g : B, v (f * g) = v f * Coalgebra.counit (R := k) g + Coalgebra.counit (R := k) f * v g) →
      (∀ v ∈ W, ∀ f ∈ P, v f = 0) →
      p ^ (Module.finrank k P + Module.finrank k W) ∣ Module.finrank k B)
    (P : Submodule k A) (W : Submodule k (A →ₗ[k] k)) (hP0 : P ≠ ⊥)
    (hP : ∀ f ∈ P, Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f)
    (hW : ∀ v ∈ W, ∀ f g : A, v (f * g) = v f * Coalgebra.counit (R := k) g + Coalgebra.counit (R := k) f * v g)
    (hPW : ∀ v ∈ W, ∀ f ∈ P, v f = 0) :
    p ^ (Module.finrank k P + Module.finrank k W) ∣ Module.finrank k A := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le

  let Q : Submodule k A := GlobalTheory.primitiveElems k A ⊓ ⨅ v ∈ W, LinearMap.ker v
  have memQ : ∀ g, g ∈ Q ↔ (comul (R := k) g = g ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] g) ∧ ∀ v ∈ W, v g = 0 := by
    intro g
    simp [Q, Submodule.mem_iInf, GlobalTheory.mem_primitiveElems, GlobalTheory.IsPrimitiveElem]
  have hPQ : P ≤ Q := fun f hf => (memQ f).2 ⟨hP f hf, fun v hv => hPW v hv f hf⟩
  have hQ0 : Q ≠ ⊥ := fun h => hP0 (le_bot_iff.1 (h ▸ hPQ))
  have hNT : Nontrivial A := by
    obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    exact ⟨x, 0, hx⟩
  have hfrob : ∀ f ∈ Q, f ^ p ∈ Q := by
    intro f hf
    obtain ⟨h1, h2⟩ := (memQ f).1 hf
    have hcf : counit (R := k) f = 0 := GlobalTheory.IsPrimitiveElem.counit_eq_zero (R := k) h1
    refine (memQ _).2 ⟨?_, fun v hv => ?_⟩
    · have : CharP (A ⊗[k] A) p :=
        charP_of_injective_algebraMap (algebraMap k (A ⊗[k] A)).injective p
      have : comul (R := k) (f ^ p) = (comul (R := k) f) ^ p :=
        map_pow (Bialgebra.comulAlgHom k A) f p
      rw [this, h1, add_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        one_pow]
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [pow_succ, hW v hv, h2 v hv, hcf]
      simp
  obtain ⟨f, hfQ, hf0, hfc⟩ := GlobalTheory.T.frobenius_stable_subspace_element k p A Q hQ0 hfrob
  obtain ⟨hfp, hfW⟩ := (memQ f).1 hfQ
  obtain ⟨hdim, hker⟩ := key k p A f hfp hf0 hfc
  have : (Ideal.span {f}).IsHopfIdeal k := isHopfIdeal_span hfp
  have : Coalgebra.IsCocomm k (A ⧸ Ideal.span {f}) := isCocomm_quot _
  have hcf : counit (R := k) f = 0 := GlobalTheory.IsPrimitiveElem.counit_eq_zero (R := k) hfp
  let π := Ideal.Quotient.mkₐ k (Ideal.span {f})
  let dm : ((A ⧸ Ideal.span {f}) →ₗ[k] k) →ₗ[k] (A →ₗ[k] k) := π.toLinearMap.dualMap
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k _
  have hdm : Function.Injective dm := LinearMap.dualMap_injective_of_surjective hπ
  let PB : Submodule k (A ⧸ Ideal.span {f}) := Q.map π.toLinearMap
  let WB : Submodule k ((A ⧸ Ideal.span {f}) →ₗ[k] k) := W.comap dm
  have hWmap : WB.map dm = W := by
    refine le_antisymm (Submodule.map_comap_le _ _) fun v hv => ?_
    have hvI : ∀ x ∈ (Ideal.span {f}).restrictScalars k, v x = 0 := by
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [hW v hv, hfW v hv, hcf]; simp
    let u : (A ⧸ Ideal.span {f}) →ₗ[k] k := ((Ideal.span {f}).restrictScalars k).liftQ v
      (fun x hx => hvI x hx)
    have hu : dm u = v := LinearMap.ext fun a => rfl
    exact ⟨u, by show dm u ∈ W; rwa [hu], hu⟩
  have hfW' : Module.finrank k WB = Module.finrank k W := by
    rw [← hWmap]; exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective dm hdm WB)
  let q : Q →ₗ[k] (A ⧸ Ideal.span {f}) := π.toLinearMap.domRestrict Q
  have hker' : LinearMap.ker q = Submodule.span k {(⟨f, hfQ⟩ : Q)} := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have hxI : x ∈ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.1 h
      obtain ⟨a, rfl⟩ := hker x hxI ((memQ x).1 hx).1
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      have : x = a • f := (congrArg Subtype.val ha).symm
      subst this
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (Submodule.smul_of_tower_mem _ a (Ideal.mem_span_singleton_self f))
  have hfQ' : Module.finrank k PB + 1 = Module.finrank k Q := by
    have h := LinearMap.finrank_range_add_finrank_ker q
    rw [hker', finrank_span_singleton (by simpa [Subtype.ext_iff] using hf0),
      LinearMap.range_domRestrict] at h
    exact h
  have hpos : 0 < Module.finrank k A := Module.finrank_pos
  have hlt : Module.finrank k (A ⧸ Ideal.span {f}) < Module.finrank k A := by
    rw [hdim] at hpos ⊢
    have : 0 < Module.finrank k (A ⧸ Ideal.span {f}) := Nat.pos_of_mul_pos_left hpos
    nlinarith
  have key2 := IH (A ⧸ Ideal.span {f}) hlt PB WB ?_ ?_ ?_
  · have hle : Module.finrank k P ≤ Module.finrank k Q := Submodule.finrank_mono hPQ
    rw [hfW'] at key2
    have h3 : p ^ (Module.finrank k Q + Module.finrank k W) ∣ Module.finrank k A := by
      rw [hdim, ← hfQ', show Module.finrank k PB + 1 + Module.finrank k W =
        (Module.finrank k PB + Module.finrank k W) + 1 by ring, pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left p key2
    exact (pow_dvd_pow p (by omega)).trans h3
  · rintro _ ⟨g, hg, rfl⟩
    have h := ((memQ g).1 hg).1
    show comul (R := k) (Ideal.Quotient.mk (Ideal.span {f}) g) = _
    rw [Bialgebra.Quotient.comul_mk, h]
    simp [π]
  · intro u hu x y
    obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := hπ y
    exact hW (dm u) hu a b
  · rintro u hu _ ⟨g, hg, rfl⟩
    exact ((memQ g).1 hg).2 (dm u) hu
end GlobalTheory.CompanionTheory.Ar.HopfCount
