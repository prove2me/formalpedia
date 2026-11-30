-- Prove2me | solution 1 for CrystallineSemistableComparison.pairing_first_chern_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:52.470559+00:00
-- url     : https://prove2.me/submissions/3744fc93-5704-476c-8227-65c316115202

import Mathlib
import Definitions.hex_f1.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_FirstChernClassUnique
import Definitions.hex_fc.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PeriodMapZEqCast
import Definitions.hex_66.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_Imports
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R} {C : PerC R} {I : Iso l K C.K₀} {β : BMap G D} {β₁ : BPhi β}
variable (hF : R.Facts) (hC : C.Facts) (Fm : FMap G C I D β₁.pull) (hL : D.Laws G) (E : EMap G D)
  {X : XEnd I} {Y : XMid D X}
namespace CrystallineSemistableComparison
theorem _root_.solution (HX : XLaws Y E β β₁ Fm) {M : Model l K} (hM : G M) (a : D.Ch M) (L : X.Ln M) (v : M.T 2)
    (y : I.D M 2) (hv : X.c1T L v) (hy : X.c1D L y) (f : Module.Dual C.K₀ (I.D M 2)) :
    (l : C.C) ^ Fm.k * C.c R.t * delta hF hC Fm a 2 (E.e a 2 v) f = C.k (f y) := by
  obtain ⟨x, hx⟩ := HX.first_chern_class_exists a hM L
  have h1 := HX.first_chern_class_unique a hM L _ _ (HX.beta_firstChern a hM L x hx) (HX.etale_firstChern a hM L v hv)
  have h2 := delta_key hF hC Fm hM h1 f
  rw [HX.psi_firstChern a hM L x y hx hy f, iP_apply] at h2
  have e : R.φ^[Fm.k] R.t = (l : R.A) ^ Fm.k * R.t := by
    simpa using phiA_iterate_tA_of_prime hF Fm.k 1
  rw [h2, e, map_mul, map_pow, map_natCast]
end CrystallineSemistableComparison
