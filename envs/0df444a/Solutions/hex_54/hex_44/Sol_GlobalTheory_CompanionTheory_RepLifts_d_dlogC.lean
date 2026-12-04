-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.d_dlogC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:22:36.950609+00:00
-- url     : https://prove2.me/submissions/f83072c4-d82d-42f1-afc3-90409dbecd51

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Theorems.hex_97.hex_64.Thm_GlobalTheory_CompanionTheory_RepLifts_lg_comp
import Theorems.hex_12.hex_c2.Thm_GlobalTheory_CompanionTheory_RepLifts_dlogC_eq
import Theorems.hex_36.hex_1f.Thm_CrystallineSemistableComparison_Auxfc_map_self
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_51.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeZcls_composable_arrows_map_zero_two
import Theorems.hex_34.hex_29.Thm_GlobalTheory_CompanionTheory_ConeZcls_map_self
import Theorems.hex_41.hex_fe.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepLifts
open GlobalTheory.CompanionTheory.CupRep
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {Q : ObjectProperty (Thick (smFun X q))}
open GlobalTheory.CompanionTheory.ConeZcls
namespace GlobalTheory.CompanionTheory.RepLifts
theorem _root_.solution (s : ℕ) (hs : ∀ T : Q.FullSubcategory, T.obj.pdPow s = ⊥) (v : ∀ T : Q.FullSubcategory, T.obj.Bˣ)
    (hv : ∀ (T T' : Q.FullSubcategory) (f : T ⟶ T'), (v T' : T'.obj.B) - f.hom.φ (v T) ∈ T'.obj.J) :
    CH.d _ 1 (dlogC Q s fun T => (v T : T.obj.B)) = 0 := by
  funext σ
  have key := lg_comp s hs v hv (σ.map' 0 1) (σ.map' 1 2)
  rw [← composable_arrows_map_zero_two σ] at key
  have h0 : ((CH.modF (sP Q).A).map (toLast 0 σ)).hom (dlogC Q s (fun T => (v T : T.obj.B)) (face 0 σ)) =
      (show (σ.obj (Fin.last 2)).obj.B from lg s v (σ.map' 1 2)) :=
    (map_self (CH.modF (sP Q).A) σ (Fin.last 2) _ _).trans (dlogC_eq s v (face 0 σ))
  have h1 : ((CH.modF (sP Q).A).map (toLast 1 σ)).hom (dlogC Q s (fun T => (v T : T.obj.B)) (face 1 σ)) =
      (show (σ.obj (Fin.last 2)).obj.B from lg s v (σ.map' 0 2)) :=
    (map_self (CH.modF (sP Q).A) σ (Fin.last 2) _ _).trans (dlogC_eq s v (face 1 σ))
  have h2 : ((CH.modF (sP Q).A).map (toLast 2 σ)).hom (dlogC Q s (fun T => (v T : T.obj.B)) (face 2 σ)) =
      (show (σ.obj (Fin.last 2)).obj.B from (σ.map' 1 2).hom.φ (lg s v (σ.map' 0 1))) :=
    congrArg (σ.map' 1 2).hom.φ (dlogC_eq s v (face 2 σ))
  have hd : CH.d (CH.modF (sP Q).A) 1 (dlogC Q s fun T => (v T : T.obj.B)) σ =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • ((CH.modF (sP Q).A).map (toLast i σ)).hom
        (dlogC Q s (fun T => (v T : T.obj.B)) (face i σ)) := rfl
  rw [hd, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul, even_two, Even.neg_pow, one_pow]
  rw [h0, h1, h2]
  change lg s v (σ.map' 1 2) + -lg s v (σ.map' 0 2) + (σ.map' 1 2).hom.φ (lg s v (σ.map' 0 1)) = 0
  rw [key]
  ring
end GlobalTheory.CompanionTheory.RepLifts
