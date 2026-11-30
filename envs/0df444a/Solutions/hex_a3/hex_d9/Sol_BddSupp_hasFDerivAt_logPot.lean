-- Prove2me | solution 1 for BddSupp.hasFDerivAt_logPot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:54.417798+00:00
-- url     : https://prove2.me/submissions/3d5785f8-f3d3-45d5-ab23-b5df3e46a524

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_63.hex_68.Thm_BddSupp_hasFDerivAt_logPotReg
public import Theorems.hex_4a.hex_ba.Thm_BddSupp_tendsto_logPotReg
public import Theorems.hex_f7.hex_5f.Thm_BddSupp_tendstoLocallyUniformly_gradPotReg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) (w : ℂ) :
    HasFDerivAt (logPot f) (gradPot f w) w :=
  hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    (hf.tendstoLocallyUniformly_gradPotReg.tendstoLocallyUniformlyOn)
    (fun n x _ => hf.hasFDerivAt_logPotReg (by positivity) x)
    (fun x _ => hf.tendsto_logPotReg x) (mem_univ w)
end BddSupp
