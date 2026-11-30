-- Prove2me | solution 1 for SYK.CLT.Setting.Z_contDiff_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:24.307269+00:00
-- url     : https://prove2.me/submissions/17d3536f-d53d-476f-ac3f-de920c939587

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Theorems.hex_fb.hex_02.Thm_SYK_CLT_Setting_Z_contDiff_couplings

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (fun g : InteractionIndex (S.N n) q → ℝ => S.Z β n (WithLp.toLp 2 g)) :=
  (S.Z_contDiff_couplings β n).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : InteractionIndex (S.N n) q => ℝ)).symm.contDiff
end Setting
end SYK.CLT
