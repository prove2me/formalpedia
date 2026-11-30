-- Prove2me | solution 1 for CrystallineSemistableComparison.plus_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:53.874232+00:00
-- url     : https://prove2.me/submissions/340cd041-145a-47cb-bf52-042bef524399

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
include hL
namespace CrystallineSemistableComparison
theorem _root_.solution (HX : XLaws Y E β β₁ Fm) {M : Model l K} (hM : G M) (a : D.Ch M) {i j : ℕ} (x : M.T i) (y : M.T j)
    (z : M.T (i + j)) (hz : M.CupT x y z) {m m' : ℕ} (b : Module.Basis (Fin m) C.K₀ (I.D M i))
    (b' : Module.Basis (Fin m') C.K₀ (I.D M j)) (f : Module.Dual C.K₀ (I.D M (i + j))) :
    delta hF hC Fm a (i + j) (E.e a (i + j) z) f = ∑ s, ∑ s', delta hF hC Fm a i (E.e a i x) (b.coord s) *
      delta hF hC Fm a j (E.e a j y) (b'.coord s') * C.k (f (X.cupD M i j (b s) (b' s'))) := by
  obtain ⟨zh, hzh⟩ := HX.cup_ex a hM (dX β a hM i (E.e a i x)) (dX β a hM j (E.e a j y))
  have h1 := HX.β_cup a hM _ _ _ hzh
  rw [dX_spec, dX_spec] at h1
  have h2 := hL.cup_smul a (R.t ^ dN β a hM i) (R.t ^ dN β a hM j) _ _ _ (E.cup a hM x y z hz)
  have h3 := hL.cup_uniq a _ _ _ _ h1 h2
  have h4 := HX.ψ_cup a hM _ _ _ hzh b b' f
  rw [delta_key hF hC Fm hM h3 f] at h4
  simp only [delta_key' hF hC Fm hM] at h4
  have hu : IsUnit (iP C Fm.k (R.t ^ dN β a hM i * R.t ^ dN β a hM j)) := by
    rw [map_mul]; exact (iP_unit hF hC _ _).mul (iP_unit hF hC _ _)
  apply hu.mul_left_cancel
  rw [h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [map_mul]
  ring
end CrystallineSemistableComparison
