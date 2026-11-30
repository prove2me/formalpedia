-- Prove2me | solution 1 for DiskNice.setIntegral_lin3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:14.4758+00:00
-- url     : https://prove2.me/submissions/67adbf46-88ea-4201-9760-f518cac13674

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution {f g h : ℂ → ℝ} {s : Set ℂ} (hf : IntegrableOn f s)
    (hg : IntegrableOn g s) (hh : IntegrableOn h s) (a b : ℝ) :
    ∫ z in s, (f z + a * g z + b * h z) = (∫ z in s, f z) + a * (∫ z in s, g z) +
      b * ∫ z in s, h z := by
  have h1 : IntegrableOn (fun z => f z + a * g z) s := hf.add (hg.const_mul a)
  rw [integral_add h1 (hh.const_mul b), integral_add hf (hg.const_mul a), integral_const_mul,
    integral_const_mul]
end DiskNice
