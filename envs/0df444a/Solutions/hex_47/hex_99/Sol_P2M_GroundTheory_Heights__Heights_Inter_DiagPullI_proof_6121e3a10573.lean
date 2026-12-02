-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagPullI_proof_6121e3a10573
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:44.505858+00:00
-- url     : https://prove2.me/submissions/06e4e10e-809f-4635-8e38-03e38ad81971

import Mathlib
import Definitions.hex_bc.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagPull
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_ee.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagPullI
import Theorems.hex_4f.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalPullback_pullDeg_add_cba51636beee
import Theorems.hex_19.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalPullback_isPull_fs_1210020f12de
import Theorems.hex_11.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalPullback_I_pull_eq_1e8439b662ca
import Theorems.hex_d9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_comap_C_ker_multiConeMap_1f1f0638bfa1
import Theorems.hex_9c.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_pull_c9953dbb0544
import Theorems.hex_b0.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_tensor_0936e44f2d46
import Theorems.hex_83.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_mem_divSupp_of_divCycle_ne_zero_8a9d5c46595e
import Theorems.hex_4a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_not_mem_ker_iff_aeval_ne_69965e549228
import Theorems.hex_98.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_ofMetrics_fs_afa86c0133a5
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 DiagRAux
noncomputable section
set_option linter.unusedSectionVars false
open DiagonalPullback
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagPullI
theorem _root_.solution (hDD : DiagDiv.Statement) (hDP : DiagPull.Statement) : DiagPullI.Statement := by
  intro I hI D S X X₀ X₁ L hX hp0 hp1 hL
  have hF : IsIntersectionFamily (I T.WBlk S.WIdx) := hI T.WBlk S.WIdx
  have hW : IsArithVar S.WW (D + 2) := S.arithWW

  have hgW : S.g ∉ S.WW := by
    have hh : aeval (T.wwCoord S.x S.δ S.e S.φ (S.a 0) (S.a 1)) S.h ≠ 0 :=
      (not_mem_ker_iff_aeval_ne _ S.h _ S.h_deg).1 S.h_nmem
    refine (not_mem_ker_iff_aeval_ne _ S.g _ S.g_deg).2 ?_
    rw [S.quot]
    refine mul_ne_zero ?_ hh
    exact sub_ne_zero.2 (S.indep.injective.ne (by decide))
  have hdiv := (hDD S.Ω S.ι S.ν S.κ S.E S.Φ S.x S.B S.e S.φ S.δ S.dualSec S.dualGen S.detGen S.chart S.a
    S.indep).2 S.n S.g S.h S.g_deg S.h_deg S.h_nmem S.quot
  have hΔhor : IsHorizontal S.Diag := by
    have h := hW.2.2.1
    unfold IsHorizontal at h ⊢
    rw [← h]
    exact comap_C_ker_multiConeMap _ _
  have hΔmem : S.Diag ∈ divSupp S.WW S.g := by
    refine mem_divSupp_of_divCycle_ne_zero fun h0 => ?_
    have := congrArg (fun z => z S.Diag) hdiv
    simp only [Finsupp.coe_sub, Pi.sub_apply, T.toZCycle, Finsupp.mapRange_apply, h0,
      Finsupp.single_eq_same] at this
    omega
  have hΔ : IsArithVar S.Diag (D + 1) :=
    (divSuppArith T.WBlk S.WIdx S.WW (D + 1)
      (HermLine.ofMetrics (fun k => maxMetric ℂ (S.WIdx k)) (fun k => (T.wwDeg S.n 1 k : ℤ))) S.g S.Diag hW
      ⟨T.wwDeg S.n 1, fun _ => rfl, S.g_deg, hgW⟩ hΔmem).1 hΔhor
  have hDP' := hDP S.Ω S.ι S.ν S.κ S.E S.Φ S.x S.e S.φ S.δ

  set b : T.YBlk → ℤ := fun k => ((X.a k).natAbs : ℤ) with hb
  set B : HermLine S.YIdx := HermLine.ofMetrics (fun k => fsMetric (S.YIdx k)) b with hB
  set B₀ : HermLine S.WIdx := HermLine.ofMetrics (fun k => fsMetric (S.WIdx k)) (I1.pullDeg (diagonalBlockIndex 0) b)
    with hB₀
  set B₁ : HermLine S.WIdx := HermLine.ofMetrics (fun k => fsMetric (S.WIdx k)) (I1.pullDeg (diagonalBlockIndex 1) b)
    with hB₁
  have hsB : IsSmoothHerm B := isSmoothHerm_ofMetrics_fs b
  have hpB0 : IsPullHerm (diagonalBlockIndex 0) (T.yyEmb 0) B B₀ := isPull_fs 0 b
  have hpB1 : IsPullHerm (diagonalBlockIndex 1) (T.yyEmb 1) B B₁ := isPull_fs 1 b
  have hsX0 : IsSmoothHerm X₀ := isSmoothHerm_pull 0 hX hp0
  have hsX1 : IsSmoothHerm X₁ := isSmoothHerm_pull 1 hX hp1
  have hsB0 : IsSmoothHerm B₀ := isSmoothHerm_ofMetrics_fs _
  have hsB1 : IsSmoothHerm B₁ := isSmoothHerm_ofMetrics_fs _
  have hpXB : ∀ (j : Fin 2) {Xj Bj : HermLine S.WIdx}, IsPullHerm (diagonalBlockIndex j) (T.yyEmb j) X Xj →
      IsPullHerm (diagonalBlockIndex j) (T.yyEmb j) B Bj → IsPullHerm (diagonalBlockIndex j) (T.yyEmb j) (X.tensor B) (Xj.tensor Bj) := by
    intro j Xj Bj hXj hBj
    refine ⟨?_, fun z => ?_⟩
    · show Xj.a + Bj.a = I1.pullDeg (diagonalBlockIndex j) (X.a + B.a)
      rw [pullDeg_add, hXj.1, hBj.1]
    · show Xj.h z * Bj.h z = X.h _ * B.h _
      rw [hXj.2, hBj.2]
  have c1 := I_pull_eq S (I T.WBlk S.WIdx) hF hΔ hDP' L hL (X.tensor B) (X₀.tensor B₀) (X₁.tensor B₁)
    (fun k => (X.a k + (X.a k).natAbs).toNat)
    (fun k => by
      show X.a k + ((X.a k).natAbs : ℤ) = _
      rw [Int.toNat_of_nonneg (by omega)])
    (isSmoothHerm_tensor hX hsB) (hpXB 0 hp0 hpB0) (hpXB 1 hp1 hpB1)
  have c2 := I_pull_eq S (I T.WBlk S.WIdx) hF hΔ hDP' L hL B B₀ B₁ (fun k => (X.a k).natAbs) (fun _ => rfl)
    hsB hpB0 hpB1
  have a0 := hF.2.1 S.Diag D L X₀ B₀ hΔ hL hsX0 hsB0
  have a1 := hF.2.1 S.Diag D L X₁ B₁ hΔ hL hsX1 hsB1
  linarith
end DiagPullI
end GroundTheory.Heights₂.Heights.Inter
