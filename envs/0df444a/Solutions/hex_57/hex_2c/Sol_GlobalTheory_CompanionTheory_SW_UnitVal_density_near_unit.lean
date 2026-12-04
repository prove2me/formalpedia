-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.UnitVal.density_near_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:25.669499+00:00
-- url     : https://prove2.me/submissions/a9030bcb-2ac3-423d-8560-7c1e33e0e7f9

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_a4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardQuadricUnit
import Definitions.hex_88.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityUnitLattice
import Theorems.hex_a0.hex_a1.Thm_GlobalTheory_CompanionTheory_SW_UnitVal_core_unit
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_GBall_exists_unif
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_nonprim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.UnitVal
open GlobalTheory.CompanionTheory.SW.LGPrim GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "𝓴" => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers F v)
local notation "res" => IsLocalRing.residue (HeightOneSpectrum.adicCompletionIntegers F v)
namespace GlobalTheory.CompanionTheory.SW.UnitVal
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {lam : Measure (Fv F v)}
    (hstd : IsStdV v lam) (h2 : Valued.v (2 : Fv F v) = 1) (B : Matrix ι ι (Fv F v))
    (hsym : B.IsSymm) (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers F) (hdet : Valued.v B.det = 1)
    (M : ℕ) (hc : Fintype.card ι = 2 * M) (hM1 : 1 ≤ M) (s : Fv F v) (hsu : Valued.v s = 1) :
    ∃ D : ℝ≥0, |(D : ℝ) - 1| ≤ 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ M ∧
      ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} →
        (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
          (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} = (D : ℝ≥0∞) * lam A := by
  obtain ⟨D, hD, hprim⟩ := core_unit lam hstd h2 ι B hsym hB hdet M hc hM1 s hsu
  obtain ⟨π, hπ⟩ := exists_unif v
  refine ⟨D, hD, fun A hA hsub => ?_⟩
  have hball : A ⊆ {z | Valued.v (z - s) < 1} := fun z hz => by
    have h3 : Valued.v (z - s) < Valued.v s := hsub hz
    rw [hsu] at h3
    exact h3
  rw [← hprim A hA hball]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hQ⟩
    refine ⟨hx, ?_, hQ⟩
    by_contra hnp
    have h5 := q_nonprim h2 hB hπ hx hnp
    have hlt : Valued.v ((2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) - s) < Valued.v s := hsub hQ
    have hv := Valuation.map_eq_of_sub_lt Valued.v hlt
    rw [hv, hsu] at h5
    refine absurd h5 (not_le.2 ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  · rintro ⟨hx, -, hQ⟩
    exact ⟨hx, hQ⟩
end GlobalTheory.CompanionTheory.SW.UnitVal
