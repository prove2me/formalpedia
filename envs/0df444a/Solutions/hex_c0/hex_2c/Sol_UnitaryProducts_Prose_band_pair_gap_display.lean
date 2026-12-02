-- Prove2me | solution 1 for UnitaryProducts.Prose.band_pair_gap_display
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:33.051402+00:00
-- url     : https://prove2.me/submissions/a5589a24-a4db-4cb7-989d-f44b241f1e68

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Theorems.hex_a3.hex_11.Thm_UnitaryProducts_Paper_angularDistance_eq_min
public import Theorems.hex_1a.hex_fa.Thm_UnitaryProducts_Paper_angularDistance_isLeast
public import Theorems.hex_14.hex_23.Thm_UnitaryProducts_Paper_circularGap_le_gb
public import Theorems.hex_86.hex_e0.Thm_UnitaryProducts_Prose_circular_phase_inf_le_min


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Prose
theorem _root_.solution {U : 𝕄} {α β θ φ : ℝ} (hθ : θ ∈ Ioo α β)
    (hφ : φ ∈ Ioo β (α + 2 * π))
    (hθs : Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hφs : Complex.exp (-I * (φ : ℂ)) ∈ spectrum ℂ U) :
    Paper.circularGap U α β ≤ sInf (Set.range (fun k : ℤ ↦ |θ - φ + 2 * π * k|)) ∧
      sInf (Set.range (fun k : ℤ ↦ |θ - φ + 2 * π * k|)) ≤ min (φ - θ) (2 * π - (φ - θ)) := by
  have hle : θ ≤ φ := (hθ.2.trans hφ.1).le
  have hwrap : φ - θ ≤ 2 * π := by linarith [hθ.1, hφ.2]
  refine ⟨?_, circular_phase_inf_le_min hle hwrap⟩
  have hg := Paper.circularGap_le_gb hθ hφ hθs hφs
  have hdist := (Paper.angularDistance_isLeast θ φ).csInf_eq
  rw [Paper.angularDistance_eq_min hle hwrap] at hdist
  exact hg.trans_eq hdist.symm
end UnitaryProducts.Prose
