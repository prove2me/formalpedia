-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:02.723798+00:00
-- url     : https://prove2.me/submissions/e9d9f48f-48fd-4743-a572-be4cab989805

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [IsDedekindDomain O] [AddCommGroup M] [Module O M] [Module.Finite O M] (σ : O →+* O) (h : M →ₗ[O] M →ₛₗ[σ] O) (q ρ n : O) (W : Submodule O M) (π : M →ₗ[O] M) (P : Ideal O), (∀ (a : O) (x : M), a • x = 0 → a = 0 ∨ x = 0) → P.IsMaximal → q ∈ P → q ≠ 0 → σ ρ = -ρ → 2 * ρ ∉ P → n ∉ P → W ≠ ⊥ → (∀ x, (∀ y, q ∣ h x y) → ∃ z, x = q • z) → (∀ x, π x ∈ W) → (∀ x ∈ W, π x = n • x) → (∀ x ∈ W, ∀ y, h x (π y) = n * h x y) → ∃ f ∈ W, h f f ∉ P := by
  intro O M _ _ _ _ _ σ h q ρ n W π P htf hP hqP hq hρ h2ρ hn hW hperf π1 π2 π3
  by_contra hcon
  push Not at hcon
  have h1 : ∀ x ∈ W, ∀ y ∈ W, h x y ∈ P := fun x hx y hy => by
    have a1 := P.sub_mem (P.sub_mem (hcon _ (W.add_mem hx hy)) (hcon x hx)) (hcon y hy)
    have a2 := P.sub_mem (P.sub_mem (hcon _ (W.add_mem (W.smul_mem ρ hx) hy)) (hcon _ (W.smul_mem ρ hx))) (hcon y hy)
    have a3 := P.add_mem (P.mul_mem_left ρ a1) a2
    have e : ρ * (h (x + y) (x + y) - h x x - h y y) +
        (h (ρ • x + y) (ρ • x + y) - h (ρ • x) (ρ • x) - h y y) = 2 * ρ * h x y := by
      simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hρ, RingHom.id_apply]
      ring
    rw [e] at a3
    exact (hP.isPrime.mem_or_mem a3).resolve_left h2ρ
  have h2 : ∀ x ∈ W, ∀ y, h x y ∈ P := fun x hx y => by
    have := h1 x hx _ (π1 y)
    rw [π3 x hx] at this
    exact (hP.isPrime.mem_or_mem this).resolve_left hn
  obtain ⟨I, hI⟩ : ∃ I : Ideal O, Ideal.span {q} = P * I :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hqP)
  obtain ⟨b, c, hc, hbc⟩ := hP.exists_inv hn
  have h3 : I • W ≤ P • I • W := by
    refine Submodule.smul_le.2 fun a ha x hx => ?_
    obtain ⟨z, hz⟩ := hperf (a • x) fun y => by
      rw [← Ideal.mem_span_singleton, hI, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm a]
      exact Ideal.mul_mem_mul (h2 x hx y) ha
    have e : a • x = b • q • π z + c • a • x := by
      rw [← map_smul, ← hz, π2 _ (W.smul_mem a hx), smul_smul b, ← add_smul, hbc, one_smul]
    rw [e]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem_smul hc (Submodule.smul_mem_smul ha hx))
    rw [← Submodule.mul_smul, ← hI]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self q) (π1 z)
  obtain ⟨s, hs1, hs⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P (I • W)
    (IsNoetherian.noetherian _) h3
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hqI : q ∈ I := Ideal.le_of_dvd ⟨P, by rw [hI, mul_comm]⟩ (Ideal.mem_span_singleton_self q)
  have h4 : q • x ∈ I • W := Submodule.smul_mem_smul hqI hx
  rcases htf s (q • x) (hs _ h4) with h0 | h0
  · rw [h0, zero_sub] at hs1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (P.neg_mem_iff.1 hs1))
  · exact (htf _ _ h0).elim hq hx0
end GlobalTheory.LatSplitPrime
