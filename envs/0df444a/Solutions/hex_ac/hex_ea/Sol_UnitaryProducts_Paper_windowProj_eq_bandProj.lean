-- Prove2me | solution 1 for UnitaryProducts.Paper.windowProj_eq_bandProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:33.118379+00:00
-- url     : https://prove2.me/submissions/5f6ced5f-0dc9-459e-9412-3f1890113140

module
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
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
open Set Filter
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) {S : Finset (Fin d)} {m c : ℝ}
    (hmem : ∀ i, i ∈ S ↔ |hA.eigenvalues i - m| ≤ c) :
    UnitaryProducts.windowProj m c A = bandProj S A := by
  classical
  have hidx : UnitaryProducts.idx hA.eigenvalues (Metric.closedBall m c) = S := by
    ext i; simp [UnitaryProducts.idx, Real.dist_eq, hmem i]
  unfold UnitaryProducts.windowProj bandProj UnitaryProducts.specProj UnitaryProducts.proj
  rw [dif_pos hA, dif_pos hA, hidx]
end UnitaryProducts.Paper
