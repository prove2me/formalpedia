-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.lead_of_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:30.310902+00:00
-- url     : https://prove2.me/submissions/c84c967c-19b7-4d37-9c14-f8a441d71b13

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
import Theorems.hex_6a.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Giv_blockEval_first
import Theorems.hex_40.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_blockEval_second
import Theorems.hex_37.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ringHom_block_ext
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Giv_blockEval_scale
import Theorems.hex_58.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_arc_form
import Theorems.hex_3c.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_DualEmbeddingBijective_injective_fef0528528f1
import Theorems.hex_16.hex_68.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e
import Theorems.hex_88.hex_27.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_second_0874477a6bad
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea
import Theorems.hex_9b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
    {k : Type} [Field k] {ρ : 𝓞 K →+* k} {π : 𝓞 K} {y₀ : Fin i → K} {m : ℕ} {g : Fin m → Fin i → K}
    {α : T → k} {M : T → Fin (m + 1) → k} (hco : IsExcCoords F F' b b' ρ π y₀ g α M) {d e : ℕ}
    {f : MRing (stackedBlocks T)} (hf : IsMultiHomog f (bidegree d e))
    (h0 : stackedFormEval b b' f = 0) : linPointMap α M f = 0 := by
  obtain ⟨-, hπ, -, hg, hα, hM0, hMj, ⟨t₀, ht₀⟩, -, -, -, -⟩ := hco
  choose cα hcα hcαρ using hα
  choose c0 hc0 hc0ρ using hM0
  choose c1 hc1 hc1ρ using hMj
  have hh : ∀ t l, ∃ c : 𝓞 K, algebraMap (𝓞 K) K c = (b' t : Fin i → K) ⬝ᵥ g l :=
    fun t l => (b' t).2 _ (hg l)
  choose h hh using hh
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hπ0 : algebraMap (𝓞 K) K π ≠ 0 := by
    intro hp
    apply ht₀
    have hc : cα t₀ = 0 := hinj (by rw [hcα, hp, map_zero, zero_smul, dotProduct_zero])
    rw [← hcαρ t₀, hc, map_zero]

  let A : T → MvPolynomial (Fin (m + 1)) (𝓞 K) :=
    fun t => C (cα t) * X 0 + ∑ l, C (π * h t l) * X l.succ
  let L : T → MvPolynomial (Fin (m + 1)) (𝓞 K) :=
    fun t => C (c0 t) * X 0 + ∑ l, C (c1 t l) * X l.succ
  let ι : MvPolynomial (Fin (m + 1)) (𝓞 K) →+* MvPolynomial (Fin (m + 1)) K :=
    map (algebraMap (𝓞 K) K)
  have hι : Function.Injective ι := map_injective _ hinj
  let p : K := algebraMap (𝓞 K) K π
  let Φ : MvPolynomial (Fin i) K →+* MvPolynomial (Fin (m + 1)) K :=
    eval₂Hom C (fun j => C p * (C (y₀ j) * X 0 + ∑ l, C (g l j) * X l.succ))
  have hΦ : Φ.comp (stackedFormEval b b') =
      blockEval (fun t => 1 * ι (A t)) (fun t => C p * ι (L t)) := by
    apply ringHom_block_ext
    · intro t
      rw [RingHom.comp_apply, DualStackedExcLeadExample.stackedFormEval_first, blockEval_first]
      refine (arc_form p y₀ g _).trans ?_
      simp only [A, ι, map_add, map_mul, map_C, map_X, map_sum, one_mul]
      rw [hcα, dotProduct_smul, smul_eq_mul, C_mul, mul_add, Finset.mul_sum, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hh]
      exact (mul_assoc _ _ _).symm
    · intro t
      rw [RingHom.comp_apply, DualStackedExcLeadExample.stackedFormEval_second, blockEval_second]
      refine (arc_form p y₀ g _).trans ?_
      simp only [L, ι, map_add, map_mul, map_C, map_X, map_sum, hc0, hc1]
  have hι2 : blockEval (fun t => ι (A t)) (fun t => ι (L t)) = ι.comp (blockEval A L) := by
    apply ringHom_block_ext
    · intro t
      simp only [RingHom.comp_apply, blockEval_first]
    · intro t
      simp only [RingHom.comp_apply, blockEval_second]
  have e1 : (C p) ^ e * ι (blockEval A L f) = 0 := by
    have h1 := congrArg (fun r => r f) hΦ
    simp only [RingHom.comp_apply, h0, map_zero] at h1
    rw [blockEval_scale _ _ _ _ hf, hι2, one_pow, one_mul, RingHom.comp_apply] at h1
    exact h1.symm
  have e2 : blockEval A L f = 0 := by
    have hCp : (C p : MvPolynomial (Fin (m + 1)) K) ≠ 0 := by
      rw [Ne, C_eq_zero]
      exact hπ0
    exact hι (by rw [map_zero]; exact (mul_eq_zero.mp e1).resolve_left (pow_ne_zero _ hCp))

  let ψ : MvPolynomial (Fin (m + 1)) (𝓞 K) →+* MvPolynomial (Option (Fin (m + 1))) k :=
    eval₂Hom (C.comp ρ) (fun j => X (some j))
  let ℓ : T → MvPolynomial (Option (Fin (m + 1))) k := fun t => ∑ j, C (M t j) * X (some j)
  have hψ : ψ.comp (blockEval A L) =
      blockEval (fun t => X (some 0) * C (α t)) (fun t => 1 * ℓ t) := by
    apply ringHom_block_ext
    · intro t
      rw [RingHom.comp_apply, blockEval_first, blockEval_first]
      simp only [A, ψ, map_add, map_mul, eval₂Hom_C, eval₂Hom_X', map_sum, RingHom.comp_apply, hcαρ,
        hπ, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      ring
    · intro t
      rw [RingHom.comp_apply, blockEval_second, blockEval_second]
      simp only [L, ψ, ℓ, map_add, map_mul, eval₂Hom_C, eval₂Hom_X', map_sum, RingHom.comp_apply, hc0ρ,
        hc1ρ, one_mul, Fin.sum_univ_succ]
  have hlin : (linPointMap α M : MRing (stackedBlocks T) →+* _) =
      blockEval (fun t => X none * C (α t)) (fun t => 1 * ℓ t) := by
    apply ringHom_block_ext
    · intro t
      rw [LinPrimeExample.linPointMap_first, blockEval_first, mul_comm]
    · intro t
      rw [LinPrimeExample.linPointMap_second, blockEval_second, one_mul]
  have e3 : blockEval (fun t => C (α t)) ℓ f = 0 := by
    have h1 := congrArg (fun r => r f) hψ
    simp only [RingHom.comp_apply, e2, map_zero] at h1
    rw [blockEval_scale _ _ _ _ hf, one_pow, mul_one] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (X_ne_zero _))
  rw [hlin, blockEval_scale _ _ _ _ hf, e3, mul_zero]
end GlobalTheory.CompanionTheory.Ar.Giv
