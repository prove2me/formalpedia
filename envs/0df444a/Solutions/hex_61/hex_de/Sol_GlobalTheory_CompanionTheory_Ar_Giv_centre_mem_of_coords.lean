-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.centre_mem_of_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:04.114222+00:00
-- url     : https://prove2.me/submissions/19a9a37d-f9c9-443d-a094-44989a356be8

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
import Theorems.hex_3c.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_DualEmbeddingBijective_injective_fef0528528f1
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea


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
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {k : Type} [Field k]
    {ρ : 𝓞 K →+* k} {π : 𝓞 K} {y₀ : Fin i → K} {m : ℕ} {g : Fin m → Fin i → K}
    {α : T → k} {M : T → Fin (m + 1) → k} (hco : IsExcCoords F F' b b' ρ π y₀ g α M) (t : T) :
    C (a t) * graphFirst t ∈ linPrime α M := by
  obtain ⟨-, hπ, -, -, hα, hM0, -⟩ := hco
  obtain ⟨c, hc, hcρ⟩ := hα t
  obtain ⟨c', hc', -⟩ := hM0 t
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have h : ((a t : ℤ) : 𝓞 K) * c = π * c' := by
    apply hinj
    rw [map_mul, map_mul, map_intCast, hc, hc', hab t, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      zsmul_eq_mul]
    ring
  have h0 : ((a t : ℤ) : k) * α t = 0 := by
    rw [← hcρ, ← map_intCast ρ, ← map_mul, h, map_mul, hπ, zero_mul]
  have h1 : linPointMap α M (C (a t)) = C ((a t : k)) := by simp [linPointMap]
  rw [linPrime, RingHom.mem_ker, map_mul, h1, LinPrimeExample.linPointMap_first, ← mul_assoc, ← C_mul, h0, C_0,
    zero_mul]
end GlobalTheory.CompanionTheory.Ar.Giv
