-- Prove2me | solution 1 for DeGiorgi.smoothGradToLp_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:57:00.76893+00:00
-- url     : https://prove2.me/submissions/ec8787fd-55bb-4681-b65a-bf55bfaad2f8

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_c2.hex_b1.Thm_DeGiorgi_smoothGradField_smul
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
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
    {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    smoothGradToLp hΩ (hu.smul c) = c • smoothGradToLp hΩ hu := by
  let _ := (inferInstance : NeZero d)
  let hgu := (smoothTestWitness hΩ hu).weakGrad_memLp
  let hgcu := (smoothTestWitness hΩ (hu.smul c)).weakGrad_memLp
  have hcongr :
      hgcu.toLp (smoothGradField (fun x => c * u x)) =
        (hgu.const_smul c).toLp (c • fun x => smoothGradField u x) :=
    MemLp.toLp_congr hgcu (hgu.const_smul c) <|
      Filter.Eventually.of_forall fun x =>
        congrFun (smoothGradField_smul c (u := u)) x
  change hgcu.toLp (smoothGradField (fun x => c * u x)) = c • hgu.toLp (smoothGradField u)
  rw [hcongr]
  exact MemLp.toLp_const_smul c hgu
end DeGiorgi
