-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_smooth_tr
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:04:22.397001+00:00
-- url     : https://prove2.me/submissions/44364252-24f4-451a-ba6a-84e519003bc7

import Definitions.hex_74.hex_52.Def_HodgeComputerFPT_Cyclic_SmoothLocalHelper

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section SmoothTrProof

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra K A] {h : A} {r : ℕ}
variable (D : SmoothCoordData K A h r)

include D in
lemma smoothTrFwd_bijective (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Bijective (smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  let fwd := smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p
  have hinj : Function.Injective fwd := fun x y hxy => by
    apply Subtype.ext
    exact deRhamAlgMap_ofBase_injective D (congrArg (fun z => z.1.1) hxy)
  have hsurj : Function.Surjective fwd := by
    rintro ⟨⟨y, hy⟩, heig⟩
    have hσy : deckDeRhamAlg ζ hζ y = y := by
      have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1
        (Int.ofNat p) (⟨y, hy⟩ : (deRhamComplex K B).obj (Int.ofNat p))).mp heig
      have h1' : (deckDeRhamChain ζ hζ).f (Int.ofNat p)
          (⟨y, hy⟩ : (deRhamComplex K B).obj (Int.ofNat p)) = ⟨y, hy⟩ :=
        h1.trans (one_smul K _)
      exact congrArg Subtype.val h1'
    -- Show `∃ α ∈ ⋀[A]^p, deRhamAlgMap f α = deckProjAlg ζ hζ 1 x` for all `x ∈ ⋀[B]^p`!
    suffices hgen : ∀ x ∈ ⋀[B]^p (KaehlerDifferential K B),
        ∃ α ∈ ⋀[A]^p (KaehlerDifferential K A), deRhamAlgMap f α = deckProjAlg ζ hζ 1 x by
      obtain ⟨α, hα, heq⟩ := hgen y hy
      refine ⟨⟨α, hα⟩, Subtype.ext (Subtype.ext ?_)⟩
      change deRhamAlgMap f α = y
      rw [heq, deckProjAlg_of_eq ζ hζ (one_pow 3) (by rw [one_smul]; exact hσy)]
    intro x hx
    refine exteriorPower_basis_add_induction D.cubicBasis p
      (fun t => ∃ α ∈ ⋀[A]^p (KaehlerDifferential K A), deRhamAlgMap f α = deckProjAlg ζ hζ 1 t)
      ⟨0, Submodule.zero_mem _, by simp⟩
      (fun t₁ t₂ ⟨α₁, hα₁, heq₁⟩ ⟨α₂, hα₂, heq₂⟩ =>
        ⟨α₁ + α₂, Submodule.add_mem _ hα₁ hα₂, by rw [map_add, map_add, heq₁, heq₂]⟩)
      (fun b idx => ?_) hx
    let w := ExteriorAlgebra.ιMulti B p (D.cubicBasis ∘ idx)
    let wA := ExteriorAlgebra.ιMulti A p (D.basis ∘ idx)
    have hwA_mem : wA ∈ ⋀[A]^p (KaehlerDifferential K A) :=
      ExteriorAlgebra.ιMulti_range A p (Set.mem_range_self _)
    by_cases h0 : ∀ k : Fin p, idx k ≠ none
    · obtain ⟨hσw, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ idx h0
      have he1 := (deckProjAlg_smul_of_fix ζ hζ b hσw).2
      have hfwA : deRhamAlgMap f wA = w := by
        rw [deRhamAlgMap_ιMulti]
        congr 1; funext k
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (h0 k)
        simp only [Function.comp_apply, hi, D.basis_some i, D.cubicBasis_some i, kaehlerMap_D]
        rfl
      refine ⟨b.p0 • wA, Submodule.smul_mem _ _ hwA_mem, ?_⟩
      rw [he1, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, hfwA, ← Algebra.smul_def]
      rfl
    · push Not at h0
      obtain ⟨k0, hk0⟩ := h0
      by_cases h1 : ∀ k : Fin p, idx k = none → k = k0
      · obtain ⟨hσw, _, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis_one_none D ζ hζ idx k0 hk0 h1
        have he1 := (deckProjAlg_smul_of_zeta ζ hζ b hσw).2
        -- Compute `deRhamAlgMap f wA = (-3 u²) • w` (since `dh = -3 u² du` at slot `k0`, `ds_i = ds_i` elsewhere)!
        have hfwA : deRhamAlgMap f wA = (-(3 : B) * CubicExt.uElem ^ 2) • w := by
          rw [deRhamAlgMap_ιMulti]
          have hupd : (fun k => kaehlerMap f (D.basis (idx k))) =
              Function.update (D.cubicBasis ∘ idx) k0
                ((-(3 : B) * CubicExt.uElem ^ 2) • D.cubicBasis (idx k0)) := by
            funext k
            by_cases hk : k = k0
            · subst hk
              simp only [Function.update_self, hk0, D.basis_none, D.cubicBasis_none, kaehlerMap_D]
              dsimp only [f, B]
              rw [SmoothCoordData.D_ofBase_h (K := K) (h := h), neg_mul]
            · have hkne : idx k ≠ none := fun h => hk (h1 k h)
              obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hkne
              simp only [Function.update_of_ne hk, Function.comp_apply, hi, D.basis_some i,
                D.cubicBasis_some i, kaehlerMap_D]
              rfl
          change ExteriorAlgebra.ιMulti B p (fun k => kaehlerMap f (D.basis (idx k))) = _
          rw [hupd, AlternatingMap.map_update_smul,
              show Function.update (D.cubicBasis ∘ idx) k0 (D.cubicBasis (idx k0)) = D.cubicBasis ∘ idx from
                Function.update_eq_self k0 (D.cubicBasis ∘ idx)]
        refine ⟨(-(3 : K)⁻¹ • b.p2) • wA, Submodule.smul_mem _ _ hwA_mem, ?_⟩
        rw [he1, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, hfwA,
            ← Algebra.smul_def, smul_smul]
        congr 1
        have h3ne : (3 : K) ≠ 0 := by norm_num
        dsimp only [f, B]
        apply CubicExt.ext <;>
          simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
            CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
            CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
            CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2]
        rw [Algebra.smul_def]
        have hinv : algebraMap K A (3 : K)⁻¹ * (3 : A) = 1 := by
          rw [← map_ofNat (algebraMap K A) 3, ← map_mul, inv_mul_cancel₀ h3ne, map_one]
        calc
          algebraMap K A (3 : K)⁻¹ * (b.p2 * (3 : A))
            = b.p2 * (algebraMap K A (3 : K)⁻¹ * (3 : A)) := by ring
          _ = b.p2 * 1 := by rw [hinv]
          _ = b.p2 := mul_one _
      · push Not at h1
        obtain ⟨k1, hk1, hne⟩ := h1
        have hw0 : w = 0 :=
          (ExteriorAlgebra.ιMulti B p).map_eq_zero_of_eq (D.cubicBasis ∘ idx)
            (show (D.cubicBasis ∘ idx) k1 = (D.cubicBasis ∘ idx) k0 by simp [hk1, hk0]) hne
        refine ⟨0, Submodule.zero_mem _, by
          change deRhamAlgMap f 0 = deckProjAlg ζ hζ 1 (b • w)
          simp [hw0]⟩
  exact ⟨hinj, hsurj⟩

end SmoothTrProof

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.SmoothTrProp.{u} where
  smoothTrFwd_bijective := @FptCyclicHomotopy.smoothTrFwd_bijective.{u}
