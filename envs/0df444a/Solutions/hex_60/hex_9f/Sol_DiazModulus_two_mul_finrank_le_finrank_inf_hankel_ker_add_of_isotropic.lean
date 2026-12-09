-- Prove2me | solution 1 for DiazModulus.two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:46.494109+00:00
-- url     : https://prove2.me/submissions/c7220f29-1535-49ca-acc7-6dec169d4544

import Mathlib

open Polynomial

namespace DiazModulus

theorem two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k ↥(degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq]; simp

instance two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_fd {k : Type*} [Field k] (n : ℕ) :
    FiniteDimensional k ↥(degreeLT k n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv k n).symm

theorem two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_finrank_comap {k : Type*} [Field k] {V W : Submodule k k[X]}
    (h : W ≤ V) : Module.finrank k ↥(W.comap V.subtype) = Module.finrank k W :=
  (Submodule.comapSubtypeEquivOfLe h).finrank_eq

/-- Core count: `dim F − dim (F ∩ K) + dim (F + K) ≤ m + 1`. -/
theorem two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_core {k : Type*} [Field k] (m : ℕ) (F K : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1))
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0)
    (hK : ∀ f : k[X], f ∈ K ↔ (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0)) :
    2 * Module.finrank k F ≤ 2 * Module.finrank k ↥(F ⊓ K) + (m + 1 - Module.finrank k K) := by
  set V := degreeLT k (m + 1) with hV
  have hKV : K ≤ V := fun f hf => ((hK f).1 hf).1
  have hFK : F ⊔ K ≤ V := sup_le hF hKV
  have : FiniteDimensional k F := Submodule.finiteDimensional_of_le hF
  have : FiniteDimensional k K := Submodule.finiteDimensional_of_le hKV
  have : FiniteDimensional k ↥(F ⊔ K) := Submodule.finiteDimensional_of_le hFK
  let φ : k[X] →ₗ[k] Module.Dual k V := ((LinearMap.mul k k[X]).compr₂ ψ).compl₂ V.subtype
  have hφ : ∀ f (g : V), φ f g = ψ (f * g) := fun _ _ => rfl
  let φ' := φ.domRestrict F
  let W : Submodule k V := (F ⊔ K).comap V.subtype
  have hrange : LinearMap.range φ' ≤ W.dualAnnihilator := by
    rintro _ ⟨f, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    simp only [W, Submodule.mem_comap, Submodule.coe_subtype] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    show φ f x = 0
    rw [hφ, ← hab, mul_add, map_add]
    have h1 : ψ ((f : k[X]) * a) = 0 := hψ _ (Submodule.mul_mem_mul f.2 ha)
    have h2 : ψ ((f : k[X]) * b) = 0 := by
      rw [mul_comm]; exact ((hK b).1 hb).2 f (hF f.2)
    rw [h1, h2, add_zero]
  have hker : Module.finrank k ↥(LinearMap.ker φ') = Module.finrank k ↥(F ⊓ K) := by
    have : LinearMap.ker φ' = (F ⊓ K).comap F.subtype := by
      ext f
      simp only [φ', LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
        Submodule.coe_subtype, Submodule.mem_inf, SetLike.coe_mem, true_and]
      rw [hK]
      constructor
      · intro h0
        refine ⟨hF f.2, fun g hg => ?_⟩
        have := congrArg (fun ℓ : Module.Dual k V => ℓ ⟨g, hg⟩) h0
        simpa [hφ] using this
      · rintro ⟨-, h0⟩
        ext x
        simp [hφ, h0 x x.2]
    rw [this]
    exact two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_finrank_comap inf_le_left
  have hrn := LinearMap.finrank_range_add_finrank_ker φ'
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hW : Module.finrank k W = Module.finrank k ↥(F ⊔ K) :=
    two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_finrank_comap hFK
  have hVd : Module.finrank k V = m + 1 := two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_finrank_degreeLT _
  have hr : Module.finrank k ↥(LinearMap.range φ') ≤ Module.finrank k ↥W.dualAnnihilator :=
    Submodule.finrank_mono hrange
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq F K
  have hle : Module.finrank k ↥(F ⊔ K) ≤ m + 1 := by
    rw [← hVd]; exact Submodule.finrank_mono hFK
  omega

/-- Step 1: if `ψ(F²) = 0` then `dim (F ∩ ker B_ψ) ≥ n − c = 2n − m − 1`. -/
theorem two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic {k : Type*} [Field k] (m : ℕ) (F K : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0)
    (hK : ∀ f : k[X], f ∈ K ↔ (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0)) :
    2 * Module.finrank k F ≤ Module.finrank k ↥(F ⊓ K) + (m + 1) := by
  have h := two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_core m F K hF ψ hψ hK
  have hKV : K ≤ degreeLT k (m + 1) := fun f hf => ((hK f).1 hf).1
  have : FiniteDimensional k K := Submodule.finiteDimensional_of_le hKV
  have h2 : Module.finrank k ↥(F ⊓ K) ≤ Module.finrank k K := Submodule.finrank_mono inf_le_right
  have h3 : Module.finrank k K ≤ m + 1 := by
    rw [← two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic_aux_finrank_degreeLT (k := k) (m + 1)]
    exact Submodule.finrank_mono hKV
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m : ℕ) (F K : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0)
    (hK : ∀ f : k[X], f ∈ K ↔ (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0)) :
    2 * Module.finrank k F ≤ Module.finrank k ↥(F ⊓ K) + (m + 1) :=
  DiazModulus.two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic m F K hF ψ hψ hK
