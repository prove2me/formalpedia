-- Prove2me | solution 1 for CrystallineSemistableComparison.gamma_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:38:28.676237+00:00
-- url     : https://prove2.me/submissions/ea468632-f03e-40b0-8d3f-c1ea297b72a4

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
import Definitions.hex_fb.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_HomApply
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Theorems.hex_c7.hex_30.Thm_CrystallineSemistableComparison_t_pow_ne
import Theorems.hex_66.hex_24.Thm_CrystallineSemistableComparison_gamma_key
import Theorems.hex_d8.hex_06.Thm_P2M_CrystallineSemistableComparison_gamma_key__f2ca0b39e8e2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R}
variable (hF : R.Facts) (β : BMap G D) (κ : PMap G D)
namespace CrystallineSemistableComparison
theorem _root_.solution {M N : Model l K} {u : M.X ⟶ N.X} {hu : u ≫ N.p = M.p} {a : D.Ch M} {b : D.Ch N}
    (m : D.Mo u hu a b) (hM : G M) (hN : G N) (j : ℕ) (y : (D.A b).N j) (φ : Module.Dual K (HdR M.q j)) :
    gamma hF β κ a j (D.pullA m j y) φ =
      gamma hF β κ b j y (φ ∘ₗ pullR j (Model.genMap u hu) (Model.genMap_q u hu)) := by
  have h1 := gamma_key hF β κ hM (x := D.pullH m j (gX β b hN j y)) (c := R.t ^ gN β b hN j) (y := D.pullA m j y)
    (by rw [β.nat m hM hN, gX_spec, map_smul]) φ
  rw [κ.nat m hM hN, gamma_key' hF β κ hN] at h1
  exact (mul_left_cancel₀ (t_pow_ne hF _) h1).symm
end CrystallineSemistableComparison
