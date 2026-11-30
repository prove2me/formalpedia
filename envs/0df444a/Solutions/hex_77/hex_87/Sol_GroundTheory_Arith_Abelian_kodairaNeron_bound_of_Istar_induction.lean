-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.kodairaNeron_bound_of_Istar_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:57:01.161287+00:00
-- url     : https://prove2.me/submissions/d7730f97-0304-4482-8765-f5a177870e80

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Theorems.hex_cc.hex_1b.Thm_GroundTheory_Arith_Abelian_stageY_deep
import Theorems.hex_70.hex_61.Thm_GroundTheory_Arith_Abelian_stageY_quad
import Theorems.hex_7b.hex_60.Thm_GroundTheory_Arith_Abelian_stageX_deep
import Theorems.hex_7b.hex_7a.Thm_GroundTheory_Arith_Abelian_stageX_quad
import Theorems.hex_17.hex_44.Thm_GroundTheory_Arith_Abelian_vc_stageY_step
import Theorems.hex_88.hex_e7.Thm_GroundTheory_Arith_Abelian_vc_stageX_step
import Theorems.hex_ee.hex_49.Thm_P2M_GroundTheory_Arith_Abelian_stageY_dvd___056233582ea8
import Theorems.hex_87.hex_9d.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_double_root_y
import Theorems.hex_d0.hex_df.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_triple_root_x
import Theorems.hex_cc.hex_65.Thm_P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8
import Theorems.hex_4d.hex_7f.Thm_GroundTheory_Arith_Abelian_KNBound_of_vc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (N : ℕ) : ∀ (d j : ℕ) (W' : WeierstrassCurve 𝒪)
    [(W'.map (algebraMap 𝒪 K)).IsElliptic], 2 ≤ j → j + d = N → ¬π ^ N ∣ W'.Δ →
      StageY π j W' → KNBound K W' 4 := by
  intro d
  induction d with
  | zero =>
    intro j W' _ hj hjd hN hS
    exfalso
    apply hN
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    exact (pow_dvd_pow π (by omega)).trans (stageY_dvd_Δ W' hπ hS)
  | succ d ih =>
    intro j W' _ hj hjd hN hS
    obtain ⟨d1, ⟨A₂, h2, hA₂⟩, ⟨A₃, h3⟩, h4, ⟨A₆, h6⟩⟩ := id hS
    by_cases hex : ∃ x y Y : 𝒪, W'.toAffine.Equation x y ∧ π ^ 2 ∣ x ∧ y = π ^ j * Y ∧
        π ∣ 2 * Y + A₃
    · obtain ⟨x, y, Y, e, hx2, rfl, hD⟩ := hex
      obtain ⟨⟨X, rfl⟩, -⟩ := stageY_deep W' hπ hj hS e hx2
        (dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) Y)
      have hQ := stageY_quad W' hπ (by omega) hS h3 h6 e
      have hS₁ := vc_stageY_step W' hπ hS h3 h6 hQ hD
      refine KNBound.of_vc K W' ⟨1, 0, 0, π ^ j * Y⟩ ?_
      obtain ⟨-, ⟨B₂, g2, -⟩, -, ⟨B₄, g4⟩, ⟨B₆, g6⟩⟩ := id hS₁
      by_cases hex' : ∃ x y X : 𝒪,
          (((⟨1, 0, 0, π ^ j * Y⟩ : VariableChange 𝒪) • W').toAffine.Equation x y) ∧
          π ^ 2 ∣ x ∧ π ∣ y ∧ x = π ^ j * X ∧ π ∣ 2 * B₂ * X + B₄
      · obtain ⟨x₁, y₁, X₁, e', hx2', dy', rfl, hD'⟩ := hex'
        obtain ⟨-, ⟨Y₁, rfl⟩⟩ := stageX_deep _ hπ hj hS₁ e' hx2' dy'
        have hQ' := stageX_quad _ hπ hj hS₁ g2 g4 g6 e'
        have hS₂ := vc_stageX_step _ hπ hj hS₁ g2 g4 g6 hQ' hD'
        refine KNBound.of_vc K _ ⟨1, π ^ j * X₁, 0, 0⟩ ?_
        exact ih (j + 1) _ (by omega) (by omega) (by rwa [vc_Δ_one, vc_Δ_one]) hS₂
      · push Not at hex'
        exact kodairaNeron_bound_of_triple_root_x K _ hπ hj hS₁ g2 g4 g6
          fun x y X e hx hy hX hD => hex' x y X e hx hy hX hD
    · push Not at hex
      exact kodairaNeron_bound_of_double_root_y K W' hπ hj hS h3 h6 fun x y Y e hx hy hD => hex x y Y e hx hy hD
end GroundTheory.Arith.Abelian
