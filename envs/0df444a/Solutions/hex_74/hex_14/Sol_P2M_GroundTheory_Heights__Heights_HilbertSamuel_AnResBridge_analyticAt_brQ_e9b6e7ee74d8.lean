-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_brQ_e9b6e7ee74d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:33:36.933693+00:00
-- url     : https://prove2.me/submissions/a2e5aeeb-a3fb-4fe3-b2fb-5e585336fb52

import Mathlib
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_4e.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeD
import Definitions.hex_7f.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeProj
import Definitions.hex_5a.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeAnalytic
import Theorems.hex_32.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brQ_eq_local_8748bbaa8f6f
import Theorems.hex_59.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_segre_lift_cf3a885e17ee

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
  (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
theorem _root_.solution (x : R.X) (j : Fin R.A.n) (hj : x ∈ (R.A.chart j).source)
    (h0 : Ψ (segre (R.lift x x)) 0 ≠ 0) :
    AnalyticAt ℂ (brQ R Ψ ∘ (R.A.chart j).symm) (R.A.chart j x) := by
  set u := R.A.chart j x
  have hsu : (R.A.chart j).symm u = x := (R.A.chart j).left_inv hj
  have hu : u ∈ (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x :=
    ⟨(R.A.chart j).map_source hj, by rw [Set.mem_preimage, hsu]; exact R.mem_U x⟩
  have hH := analyticAt_segre_lift R Ψ x j hu
  have hH0 : AnalyticAt ℂ (fun v => Ψ (segre (R.lift x ((R.A.chart j).symm v))) 0) u :=
    analyticAt_pi_iff.mp hH 0
  have hne : Ψ (segre (R.lift x ((R.A.chart j).symm u))) 0 ≠ 0 := by rw [hsu]; exact h0
  have hF : AnalyticAt ℂ (fun v => fun i : Fin e =>
      Ψ (segre (R.lift x ((R.A.chart j).symm v))) i.succ /
        Ψ (segre (R.lift x ((R.A.chart j).symm v))) 0) u :=
    analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp hH i.succ).div hH0 hne
  refine hF.congr ?_
  filter_upwards [((R.A.chart j).isOpen_inter_preimage_symm (R.isOpen_U x)).mem_nhds hu,
    hH0.continuousAt.eventually_ne hne] with v hv hv0
  exact (brQ_eq_local R Ψ hv.2).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
