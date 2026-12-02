-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_truncated_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:26.163546+00:00
-- url     : https://prove2.me/submissions/3b6f101d-961c-40bf-8e50-907aacde4d3a

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_58.hex_d2.Thm_UnitaryProducts_PaperProof_gap_factor_count_exists
public import Theorems.hex_38.hex_c9.Thm_UnitaryProducts_PaperProof_ex_unit_transfer_bounds
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H : ℝ → 𝕄) (U : ℕ → ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hc : DifferentiableOn ℝ H (Icc (0 : ℝ) 1)) (L : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ L * |t - s|)
    (hwidth : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j| ≤ 2)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution (fun t ↦ H (t / T)) (U T) 0 T)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1))
    (C : NNReal) {K δ g : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hg : 0 < g)
    (hsmall : δ * g ≤ 1)
    (hcont : ∀ T : ℕ, 0 < T → ‖(1 - Q) * U T T * P‖ ≤ (C : ℝ) / T)
    (hM : (C : ℝ) + cellConstant 2 *
        (‖derivWithin H (Icc (0 : ℝ) 1) 0‖ + ‖derivWithin H (Icc (0 : ℝ) 1) 1‖) +
        (1 / 24 + frameMult 2) * L +
        (cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2) *
          unitSupNorm (derivWithin H (Icc (0 : ℝ) 1)) ^ 2 ≤ K / g) :
    ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ (2 * K + 2) / (δ * g) ∧
      ∀ k : ℕ,
        let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin (d + 1),
          (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
        Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
        ‖(1 - Q) * (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1 * P‖ ≤ δ := by
  obtain ⟨T, hT, hcount, herr⟩ := gap_factor_count_exists
    (error := fun T ↦ (2 * K) / ((T : ℝ) * g)) (K := 2 * K)
    (by positivity) hδ hg hsmall (fun _ _ ↦ le_rfl)
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let Hd := derivWithin H (Icc (0 : ℝ) 1)
  let A := cellConstant 2 * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + frameMult 2) * L +
    (cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2) * unitSupNorm Hd ^ 2
  have hMA : (C : ℝ) + A ≤ K / g := by simpa only [A, Hd, add_assoc] using hM
  have hbudget : 2 * ((C : ℝ) + A) / δ ≤ T := by
    apply (div_le_iff₀ hδ).mpr
    calc
      2 * ((C : ℝ) + A) ≤ 2 * (K / g) := mul_le_mul_of_nonneg_left hMA (by norm_num)
      _ = ((2 * K) / ((T : ℝ) * g)) * T := by field_simp [hTr.ne', hg.ne']
      _ ≤ δ * T := mul_le_mul_of_nonneg_right herr hTr.le
      _ = T * δ := mul_comm _ _
  refine ⟨T, hT, hcount, ?_⟩
  intro k σ hbits
  have hdiff : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ i q,
      |(hH _ (walkCubic_sample hj)).eigenvalues i -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ 2 :=
    fun j hj i q ↦ hwidth _ (walkCubic_sample hj) i q
  have htransfer := ex_unit_transfer_bounds 2 (by linarith [pi_gt_three]) H (U T)
    T k hT hH L ⟨fun s hs ↦ (hc s hs).hasDerivWithinAt, hlip⟩
    ((hasSampleWidth_iff hH).2 hdiff) (hU T hT) P Q hP hQ hPc hQc C δ hδ (hcont T hT)
  change 2 * ((C : ℝ) + A) / δ ≤ T →
    Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) → _ at htransfer
  exact htransfer hbudget hbits
end UnitaryProducts.PaperProof
