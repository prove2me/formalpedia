-- Prove2me | solution 1 for CrystallineSemistableComparison.gamma_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:38:20.498924+00:00
-- url     : https://prove2.me/submissions/40114079-feca-4ae1-9dde-0829a98749d7

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
import Definitions.hex_fb.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_HomApply
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Theorems.hex_c7.hex_30.Thm_CrystallineSemistableComparison_t_pow_ne
import Theorems.hex_66.hex_24.Thm_CrystallineSemistableComparison_gamma_key
import Theorems.hex_d8.hex_06.Thm_P2M_CrystallineSemistableComparison_gamma_key__f2ca0b39e8e2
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R}
variable (hF : R.Facts) (β : BMap G D) (κ : PMap G D)
namespace CrystallineSemistableComparison
theorem _root_.solution (hL : D.Laws G) {M : Model l K} {a : D.Ch M} (hM : G M) {i j : ℕ} (y₁ : (D.A a).N i)
    (y₂ : (D.A a).N j) (y₃ : (D.A a).N (i + j)) (hc : (D.A a).cup y₁ y₂ y₃) {m m' : ℕ}
    (b : Module.Basis (Fin m) K (HdR M.q i)) (b' : Module.Basis (Fin m') K (HdR M.q j))
    (φ : Module.Dual K (HdR M.q (i + j))) :
    gamma hF β κ a (i + j) y₃ φ = ∑ s, ∑ s', gamma hF β κ a i y₁ (b.coord s) * gamma hF β κ a j y₂ (b'.coord s') *
      R.o (φ (κ.cupR M i j (b s) (b' s'))) := by
  obtain ⟨z, hz⟩ := hL.cup_ex a (gX β a hM i y₁) (gX β a hM j y₂)
  have hc' := β.cup a hM _ _ z hz
  rw [gX_spec, gX_spec] at hc'
  have e := hL.cup_uniq a _ _ _ _ hc' (hL.cup_smul a _ _ y₁ y₂ y₃ hc)
  have h1 := gamma_key hF β κ hM e φ
  rw [κ.cup a hM _ _ z hz b b' φ] at h1
  simp only [gamma_key' hF β κ hM] at h1
  have ht := mul_ne_zero (t_pow_ne hF (gN β a hM i)) (t_pow_ne hF (gN β a hM j))
  apply mul_left_cancel₀ ht
  rw [← map_mul, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [map_mul]
  ring
end CrystallineSemistableComparison
