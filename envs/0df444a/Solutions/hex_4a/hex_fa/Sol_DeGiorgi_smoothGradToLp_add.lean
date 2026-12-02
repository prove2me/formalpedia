-- Prove2me | solution 1 for DeGiorgi.smoothGradToLp_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:56:54.514079+00:00
-- url     : https://prove2.me/submissions/f3389b0d-bd53-448c-b8fe-c4a67a8a01cc

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_ff.hex_d4.Thm_DeGiorgi_smoothGradField_add
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothGradToLp hΩ (hu.add hv) = smoothGradToLp hΩ hu + smoothGradToLp hΩ hv := by
  let _ := (inferInstance : NeZero d)
  let hgu := (smoothTestWitness hΩ hu).weakGrad_memLp
  let hgv := (smoothTestWitness hΩ hv).weakGrad_memLp
  let hguv := (smoothTestWitness hΩ (hu.add hv)).weakGrad_memLp
  have hcongr :
      hguv.toLp (smoothGradField (fun x => u x + v x)) =
        (hgu.add hgv).toLp (fun x => smoothGradField u x + smoothGradField v x) :=
    MemLp.toLp_congr hguv (hgu.add hgv) <|
      Filter.Eventually.of_forall fun x =>
        congrFun (smoothGradField_add hu.1 hv.1) x
  change hguv.toLp (smoothGradField (fun x => u x + v x)) =
      hgu.toLp (smoothGradField u) + hgv.toLp (smoothGradField v)
  rw [hcongr]
  exact MemLp.toLp_add hgu hgv
end DeGiorgi
