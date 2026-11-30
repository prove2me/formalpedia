-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.occE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:31.237444+00:00
-- url     : https://prove2.me/submissions/d521fbc8-4cc3-44d5-bebf-4f9d21751ac7

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector
import Theorems.hex_df.hex_68.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occ1
import Theorems.hex_73.hex_6c.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_map_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution {U : Type*} [AddCommGroup U] [Module k U]
    {Γ m n d J : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq m] [DecidableEq n]
    (a : Γ → C →+* C) (R : Γ → Matrix m m k) (Φ : Matrix m n C) (hΦi : Function.Injective Φ.mulVec) (w : Γ → n → C)
    (hΦ : ∀ σ, (R σ).map (algebraMap k C) * Φ.map (a σ) = Φ * diagonal (w σ))
    (TV : J → Matrix m m k) (TH : J → Matrix n n k)
    (hT : ∀ j, (TV j).map (algebraMap k C) * Φ = Φ * (TH j).map (algebraMap k C)) (θ : J → k)
    (y : n → k) (hy : y ≠ 0) (c : Γ → C) (hw : ∀ σ p, y p ≠ 0 → w σ p = c σ)
    (he : ∀ j, (TH j - θ j • (1 : Matrix n n k)) ^ 1 *ᵥ y = 0)
    (E : (m → k) →ₗ[k] U) (hE : Function.Injective E) (op : J → Module.End k U) (hop : ∀ j v, op j (E v) = E (TV j *ᵥ v))
    (g : Γ → Module.End k U) (hg : ∀ σ v, g σ (E v) = E (R σ *ᵥ v))
    (V : Submodule k U) (hV : V = ⨅ j, Module.End.eigenspace (op j) (θ j)) (b : Module.Basis d k V) (ρ : Γ → Matrix d d k)
    (hρ : ∀ σ q, g σ (b q) = ∑ p, ρ σ p q • (b p).1) :
    ∃ (S : Finset k) (z : d → C), z ≠ 0 ∧ ∀ σ, (∀ x ∈ S, a σ (algebraMap k C x) = algebraMap k C x) →
      (ρ σ).map (algebraMap k C) *ᵥ (fun q => a σ (z q)) = c σ • z := by
  classical
  have hpow : ∀ j (N : ℕ) v, ((op j - θ j • 1) ^ N) (E v) = E ((TV j - θ j • (1 : Matrix m m k)) ^ N *ᵥ v) := by
    intro j N
    induction N with
    | zero => intro v; simp
    | succ N ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, ← mulVec_mulVec, ← ih]
      congr 1
      simp [hop, sub_mulVec, smul_mulVec]
  have hmem : ∀ v, E v ∈ V ↔ ∀ j, (TV j - θ j • (1 : Matrix m m k)) ^ 1 *ᵥ v = 0 := fun v => by
    rw [hV, Submodule.mem_iInf]
    refine forall_congr' fun j => ?_
    rw [Module.End.mem_eigenspace_iff, ← map_eq_zero_iff _ hE, ← hpow, pow_one, LinearMap.sub_apply, sub_eq_zero]
    rfl
  have hst : ∀ σ (u : V), g σ u ∈ V ∧ ∀ h : g σ u ∈ V, ⇑(b.repr ⟨g σ u, h⟩) = ρ σ *ᵥ ⇑(b.repr u) := by
    intro σ u
    have h1 : g σ u = ((∑ p, (ρ σ *ᵥ ⇑(b.repr u)) p • b p : V) : U) := by
      have h0 : (u : U) = ∑ q, b.repr u q • (b q).1 := by
        conv_lhs => rw [← b.sum_repr u]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      have hρ' : ∀ q, g σ (b q).1 = ∑ p, ρ σ p q • (b p).1 := hρ σ
      rw [h0, map_sum, Submodule.coe_sum]
      simp only [mulVec, dotProduct, Submodule.coe_smul]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, hρ', Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [smul_smul, mul_comm]
    refine ⟨h1 ▸ Subtype.property _, fun h => ?_⟩
    rw [show (⟨g σ u, h⟩ : V) = ∑ p, (ρ σ *ᵥ ⇑(b.repr u)) p • b p from Subtype.ext h1]
    exact b.repr_sum_self _
  let W : Submodule k (m → k) := V.comap E
  let e := Module.finBasis k W
  let B : Matrix m (Fin (Module.finrank k W)) k := fun p q => (e q).1 p
  have hB : ∀ u, B *ᵥ u = ((∑ q, u q • e q : W) : m → k) := fun u => funext fun p => by
    simp [B, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hR : ∀ σ (v : W), R σ *ᵥ v.1 ∈ W := fun σ v => by
    change E _ ∈ V
    rw [← hg]
    exact (hst σ ⟨E v, v.2⟩).1
  let ρ' : Γ → Matrix (Fin (Module.finrank k W)) (Fin (Module.finrank k W)) k := fun σ p q => e.repr ⟨_, hR σ (e q)⟩ p
  let A : Matrix d (Fin (Module.finrank k W)) k := fun p q => b.repr ⟨E (e q), (e q).2⟩ p
  have hA : ∀ u, A *ᵥ u = ⇑(b.repr ⟨E (∑ q, u q • e q : W), (∑ q, u q • e q : W).2⟩) := fun u => by
    have : (⟨E (∑ q, u q • e q : W), (∑ q, u q • e q : W).2⟩ : V) = ∑ q, u q • (⟨E (e q), (e q).2⟩ : V) :=
      Subtype.ext (by simp)
    rw [this]
    funext p
    simp only [A, mulVec, dotProduct, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hinj : ∀ u u' : Fin (Module.finrank k W) → k, (∑ q, u q • e q : W) = ∑ q, u' q • e q → u = u' := fun u u' h => by
    have := congrArg (fun t => ⇑(e.repr t)) h
    simpa only [e.repr_sum_self] using this
  have hcol : ∀ σ q, (∑ p, ρ' σ p q • e p : W) = ⟨_, hR σ (e q)⟩ := fun σ q => e.sum_repr _
  obtain ⟨z, hz, hz'⟩ := occ1 a R Φ hΦi w hΦ TV TH hT θ y hy c hw he B
    (fun u u' h => hinj u u' (Subtype.ext (by rw [← hB, ← hB]; exact h)))
    (fun v hv => ⟨e.repr ⟨v, (hmem v).2 hv⟩, by rw [hB, e.sum_repr]⟩) ρ'
    (fun σ => by
      ext p q
      exact (congrFun ((hB fun r => ρ' σ r q).trans (congrArg Subtype.val (hcol σ q))) p).symm)
  have hAi : Function.Injective A.mulVec := fun u u' h => hinj u u' (by
    rw [hA, hA] at h
    exact Subtype.ext (hE (congrArg Subtype.val (b.repr.injective (DFunLike.coe_injective h)))))
  have hAρ : ∀ σ, ρ σ * A = A * ρ' σ := fun σ => by
    ext p q
    have h1 := congrFun ((hst σ ⟨E (e q), (e q).2⟩).2 (hst σ _).1) p
    have h2 := congrFun (hA fun r => ρ' σ r q) p
    refine h1.symm.trans (Eq.trans ?_ h2.symm)
    congr 2
    exact Subtype.ext (by rw [hcol]; exact hg σ _)
  refine ⟨(Finset.univ.image y ∪ Finset.univ.image fun t : m × _ => B t.1 t.2) ∪ Finset.univ.image fun t : d × _ => A t.1 t.2,
    A.map (algebraMap k C) *ᵥ z, fun h0 => hz (map_injective (C := C) A hAi (by rw [h0, mulVec_zero])), fun σ hS => ?_⟩
  have h3 := hz' σ (fun p => hS _ (by simp)) fun p q => hS _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(p, q), Finset.mem_univ _, rfl⟩)))
  have h4 : (A.map (algebraMap k C)).map (a σ) = A.map (algebraMap k C) := by
    ext p q; exact hS _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p, q), Finset.mem_univ _, rfl⟩))
  have h5 : (fun q => a σ ((A.map (algebraMap k C) *ᵥ z) q)) = A.map (algebraMap k C) *ᵥ fun q => a σ (z q) := funext fun p => by
    rw [RingHom.map_mulVec, h4]; rfl
  rw [h5, mulVec_mulVec, ← Matrix.map_mul, hAρ, Matrix.map_mul, ← mulVec_mulVec, h3, mulVec_smul]
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
