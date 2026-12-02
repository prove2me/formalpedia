-- Prove2me | solution 1 for UnitaryProducts.Prose.endpoint_projector_eq_directed_and_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:06.7347+00:00
-- url     : https://prove2.me/submissions/568c6686-8438-44d6-bdb4-924d87428137

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_52.hex_a9.Thm_UnitaryProducts_Prose_norm_sub_eq_directed_of_lt_one
public import Theorems.hex_1c.hex_b7.Thm_UnitaryProducts_Paper_hull_windowProj_eq_bandProj
public import Theorems.hex_35.hex_fc.Thm_UnitaryProducts_Paper_leakage_le_of_endpoint_approximation_sharp
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol
public import Theorems.hex_2d.hex_d5.Thm_UnitaryProducts_isStarProjection_windowProj
public import Theorems.hex_ce.hex_ef.Thm_UnitaryProducts_solvesSchrodinger_evol
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {S : Finset (Fin d)}
    (hS : Paper.IsBand hA S) (he : ‖A - D‖ < Paper.bandGap hA hS / 2) :
    ‖Paper.bandProj S A - Paper.bandProj S D‖ =
      ‖(1 - Paper.bandProj S D) * Paper.bandProj S A‖ ∧
    ‖(1 - Paper.bandProj S D) * Paper.bandProj S A‖ ≤
      ‖A - D‖ / (Paper.bandGap hA hS - ‖A - D‖) := by
  have hU : Paper.IsEvolution (fun _ ↦ A) (evol A) 0 1 := by
    refine ⟨(continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_evol A t).continuousAt).continuousOn, evol_zero A,
      fun t _ ↦ star_evol_mul_self hA t, ∅, Set.countable_empty,
      fun t ht _ ↦ solvesSchrodinger_evol A 0 1 t ht⟩
  have hb := (Paper.leakage_le_of_endpoint_approximation_sharp one_pos
    (fun _ _ ↦ hA) hU hS hS hD hD he he (1 : 𝕄)).2.1
  have hgap : 0 < Paper.bandGap hA hS := by linarith [norm_nonneg (A - D)]
  have hclose : ‖Paper.bandProj S A - Paper.bandProj S D‖ < 1 :=
    hb.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨hP, hQ⟩ := Paper.hull_windowProj_eq_bandProj hA hD hS he
  have hprojP : IsStarProjection (Paper.bandProj S A) :=
    hP ▸ isStarProjection_windowProj _ _ A
  have hprojQ : IsStarProjection (Paper.bandProj S D) :=
    hQ ▸ isStarProjection_windowProj _ _ D
  have heq := norm_sub_eq_directed_of_lt_one hprojP hprojQ hclose
  exact ⟨heq, heq ▸ hb⟩
end UnitaryProducts.Prose
