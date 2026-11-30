-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.locmax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:03.313387+00:00
-- url     : https://prove2.me/submissions/35363db6-0054-4660-b4e7-649efe5ded30

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
import Theorems.hex_bb.hex_2f.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_core
import Theorems.hex_f9.hex_7b.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_exists_char
import Theorems.hex_36.hex_2a.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_count_hom
import Theorems.hex_62.hex_c1.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_arith_pi
import Theorems.hex_b0.hex_98.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_arith_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {E : Type} [Field E] [NumberField E] {k W : Type} [Field k] [IsAlgClosed k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [Module (k ⊗[ℤ] 𝓞 E) W] [IsScalarTower k (k ⊗[ℤ] 𝓞 E) W] (r : ℕ)
    (hch : ∀ a : 𝓞 E,
      (Algebra.lsmul k k W ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) : Module.End k W).charpoly =
      (Algebra.lsmul k k (k ⊗[ℤ] 𝓞 E) ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) :
        Module.End k (k ⊗[ℤ] 𝓞 E)).charpoly ^ r)
    (hker : ∀ a : 𝓞 E, a ≠ 0 → Module.finrank k (LinearMap.ker
      (Algebra.lsmul k k W ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) : Module.End k W)) ≤
        r * padicValNat p (Algebra.norm ℤ a).natAbs)
    (m : Ideal (k ⊗[ℤ] 𝓞 E)) (hm : m.IsMaximal) :
    ∃ x : Fin r → W, (⊤ : Submodule (k ⊗[ℤ] 𝓞 E) W) ≤
      Submodule.span (k ⊗[ℤ] 𝓞 E) (Set.range x) ⊔ m • (⊤ : Submodule (k ⊗[ℤ] 𝓞 E) W) := by
  classical
  obtain ⟨χ0, rfl⟩ := exists_char (k := k) m hm
  let inc : 𝓞 E →+* k ⊗[ℤ] 𝓞 E :=
    (Algebra.TensorProduct.includeRight : 𝓞 E →ₐ[ℤ] k ⊗[ℤ] 𝓞 E).toRingHom
  have hinc : ∀ a, inc a = (1 : k) ⊗ₜ[ℤ] a := fun a => rfl
  let ψ : 𝓞 E →+* k := χ0.toRingHom.comp inc
  have hψ : ∀ a, ψ a = χ0 ((1 : k) ⊗ₜ[ℤ] a) := fun a => rfl
  have hpne : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hw0 : RingHom.ker ψ ≠ ⊥ := by
    intro h
    have : (p : 𝓞 E) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
    rw [h, Ideal.mem_bot] at this
    exact hpne this
  haveI hw : (RingHom.ker ψ).IsMaximal := (RingHom.ker_isPrime ψ).isMaximal hw0
  obtain ⟨π, hπ0, hπw, hπ⟩ := arith_pi p _ hw0
  obtain ⟨θ, hθ1, hθ2, hθ3⟩ := arith_theta p _ hw0
  letI : Field (𝓞 E ⧸ RingHom.ker ψ) := Ideal.Quotient.field _
  haveI : Finite (𝓞 E ⧸ RingHom.ker ψ) := Ideal.finiteQuotientOfFreeOfNeBot _ hw0
  obtain ⟨hfin, hcard⟩ := count_hom (F := 𝓞 E ⧸ RingHom.ker ψ) p (RingHom.kerLift ψ)
  haveI := Fintype.ofFinite ((𝓞 E ⧸ RingHom.ker ψ) →+* k)
  let χ : ((𝓞 E ⧸ RingHom.ker ψ) →+* k) → (k ⊗[ℤ] 𝓞 E →ₐ[k] k) := fun j =>
    Algebra.TensorProduct.lift (AlgHom.id k k)
      (j.comp (Ideal.Quotient.mk (RingHom.ker ψ))).toIntAlgHom (fun _ _ => Commute.all _ _)
  have hχ : ∀ j (c : k) (a : 𝓞 E),
      χ j (c ⊗ₜ[ℤ] a) = c * j (Ideal.Quotient.mk (RingHom.ker ψ) a) := fun j c a => rfl
  have h0 : χ (RingHom.kerLift ψ) = χ0 := by
    apply Algebra.TensorProduct.ext'
    intro c a
    rw [hχ, RingHom.kerLift_mk, hψ, ← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  have := core (W := W) ((1 : k) ⊗ₜ[ℤ] θ : k ⊗[ℤ] 𝓞 E) ((1 : k) ⊗ₜ[ℤ] π) r (hch θ) ?_ χ ?_ ?_ ?_
    (RingHom.kerLift ψ)
  · rwa [h0] at this
  · obtain ⟨N, b, hb⟩ := hθ1 π hπw
    refine ⟨N, ?_⟩
    have hp0 : ((p : ℕ) : k ⊗[ℤ] 𝓞 E) = 0 := by
      rw [← map_natCast (algebraMap k (k ⊗[ℤ] 𝓞 E)), CharP.cast_eq_zero, map_zero]
    rw [← hinc, ← hinc, ← map_mul, ← map_pow, hb, map_mul, map_natCast, hp0, zero_mul]
  · intro j j' hjj
    simp only [hχ, one_mul] at hjj
    refine RingHom.ext fun y => ?_
    by_cases hy : y = 0
    · rw [hy, map_zero, map_zero]
    · obtain ⟨n, rfl⟩ := hθ3 y hy
      rw [map_pow, map_pow, hjj]
  · intro j
    rw [hχ, one_mul]
    exact (map_ne_zero_iff j j.injective).2 hθ2
  · have h := hker π hπ0
    rwa [hπ _ hcard, Nat.card_eq_fintype_card] at h
end PositivityTheory.Xgn.KernelRankAlgebraic
