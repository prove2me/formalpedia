-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Pf.tw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:07:56.156245+00:00
-- url     : https://prove2.me/submissions/50879c29-5d4c-4e7a-b6e4-4c70490b3903

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_0c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_IsLocallyConstantIndicatorOne
import Theorems.hex_80.hex_6a.Thm_PositivityTheory_RgUd_AB_Pf_comp_mem_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi GlobalTheory.BZMir GroundTheory.Automorphic.Whittaker
  GlobalTheory.SplitDict
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Pf
theorem _root_.solution {n : ℕ} (h : GL (Fin (n + 1)) k) {F : Mx k n × Vc k n → ℂ} (hF : F ∈ SB (Mx k n × Vc k n)) :
    (fun q : Mx k n × Vc k n => F (cj h⁻¹ q.1, (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *ᵥ q.2)) ∈
      SB (Mx k n × Vc k n) :=
  comp_mem_SB ((recCjHomeo h⁻¹).prodCongr (mvHomeo (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ
    ((h⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ
    (by rw [← transpose_mul, Units.inv_mul, transpose_one]) (by rw [← transpose_mul, Units.mul_inv, transpose_one]))) hF
end PositivityTheory.RgUd.AB.Pf
