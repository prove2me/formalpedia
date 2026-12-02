-- Prove2me | solution 1 for UnitaryProducts.Prose.commuting_rescaled_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:31.988586+00:00
-- url     : https://prove2.me/submissions/d9124c66-8454-48e7-b283-12bd7d19c37b

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_61.hex_b0.Thm_UnitaryProducts_Prose_commuting_evolution_integral
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d] {H U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hreg : IsRegulated H 0 1)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t))
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    U T = NormedSpace.exp (-I • ∫ t in (0 : ℝ)..T, H (t / T)) := by
  have hscale {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  exact commuting_evolution_integral hT.le (regulated_rescale hT hreg)
    (fun t ht ↦ hh _ (hscale ht)) (fun s hs t ht ↦ hc _ (hscale hs) _ (hscale ht)) hU
end UnitaryProducts.Prose
