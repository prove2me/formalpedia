-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstChernComparison.u_coc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:20.028306+00:00
-- url     : https://prove2.me/submissions/0851b3bc-d1d5-477a-aac8-b5ec702497cd

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FirstChernComparison
theorem _root_.solution (D : E.LineData X) {U₀ U₁ U₂ : Type} [CommRing U₀] [CommRing U₁] [CommRing U₂]
    (f₁ : U₀ →+* U₁) (f₂ : U₁ →+* U₂) (f₃ : U₀ →+* U₂) (hf : f₃ = f₂.comp f₁)
    (p₀ : Spec (CommRingCat.of U₀) ⟶ D.Y) (p₁ : Spec (CommRingCat.of U₁) ⟶ D.Y) (p₂ : Spec (CommRingCat.of U₂) ⟶ D.Y)
    (h₁ : (Spec.map (CommRingCat.ofHom f₁) ≫ p₀) ≫ D.f = p₁ ≫ D.f)
    (h₂ : (Spec.map (CommRingCat.ofHom f₂) ≫ p₁) ≫ D.f = p₂ ≫ D.f)
    (h₃ : (Spec.map (CommRingCat.ofHom f₃) ≫ p₀) ≫ D.f = p₂ ≫ D.f) :
    f₂ ((Scheme.ΓSpecIso (CommRingCat.of U₁)).hom.hom (D.u _ _ h₁)) *
      (Scheme.ΓSpecIso (CommRingCat.of U₂)).hom.hom (D.u _ _ h₂) =
      (Scheme.ΓSpecIso (CommRingCat.of U₂)).hom.hom (D.u _ _ h₃) := by
  subst hf
  have e : Spec.map (CommRingCat.ofHom (f₂.comp f₁)) = Spec.map (CommRingCat.ofHom f₂) ≫ Spec.map (CommRingCat.ofHom f₁) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have h12 : (Spec.map (CommRingCat.ofHom f₂) ≫ Spec.map (CommRingCat.ofHom f₁) ≫ p₀) ≫ D.f =
      (Spec.map (CommRingCat.ofHom f₂) ≫ p₁) ≫ D.f := by
    simpa only [Category.assoc] using congrArg (Spec.map (CommRingCat.ofHom f₂) ≫ ·) h₁
  have A := u_map D f₂ _ _ h₁ _ _ rfl rfl h12
  have c := D.coc _ _ _ h12 h₂
  have e3 : ∀ (a : Spec (CommRingCat.of U₂) ⟶ D.Y) (ha : a = Spec.map (CommRingCat.ofHom f₂) ≫ Spec.map (CommRingCat.ofHom f₁) ≫ p₀)
      (hh : a ≫ D.f = p₂ ≫ D.f), D.u a p₂ hh = D.u _ p₂ (h12.trans h₂) := by
    intro a ha hh; subst ha; rfl
  rw [← A, ← map_mul, ← Units.val_mul, c, e3 _ (by rw [e, Category.assoc]) h₃]
end GlobalTheory.CompanionTheory.FirstChernComparison
