-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTopChart.addC_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:04:50.25548+00:00
-- url     : https://prove2.me/submissions/cf809113-b491-46dd-9b9d-294719cbaacd

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_2a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueTopGradedRep
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTopChart
open GlobalTheory.CompanionTheory.CupRep GlobalTheory.CompanionTheory.CocProd
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.ConeTopChart
theorem _root_.solution {s : ℕ} {V : X.Opens} {d : ℕ} {t : Fin d → Γ(X, V)} {E : Frame (sP (KS q s {V})) d}
    {ε : Γ(X, V) ≃+* (sP (KS q s {V})).A.obj E.D} (hL : IsLoc q s t E ε) (σ : ∀ T, E.D ⟶ T) (k : Fin d)
    (u : ComposableArrows (KS q s {V}).FullSubcategory 1) :
    (show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from
      addC (KS q s {V}) (fun T => liftV T.obj (ks_in q s V _ T.property) (t k)) u) -
    (∑ i, E.form σ ![i] (if k = i then 1 else 0) u +
      ((show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from liftV (u.obj (Fin.last 1)).obj (ks_in q s V _ (u.obj (Fin.last 1)).property) (t k)) -
        ((sP (KS q s {V})).A.map (σ _)).hom (ε (t k)) -
       ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom
        ((show (sP (KS q s {V})).A.obj (u.obj 0) from liftV (u.obj 0).obj (ks_in q s V _ (u.obj 0).property) (t k)) -
          ((sP (KS q s {V})).A.map (σ _)).hom (ε (t k))))) = 0 := by
  rw [Finset.sum_eq_single k (fun i _ hi => by
    rw [if_neg (Ne.symm hi)]; unfold Frame.form; rw [map_zero, mul_zero]) (by simp), if_pos rfl]
  unfold Frame.form Frame.a
  rw [Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, map_one, mul_one]
  have hφ : u.map (homOfLE (Fin.le_last (0 : Fin 1).succ)) = 𝟙 _ := by rw [← u.map_id]; rfl
  rw [hφ, (sP (KS q s {V})).A.map_id, hL.2.2.2.2 k, Functor.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply]
  change (show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from liftV (u.obj (Fin.last 1)).obj (ks_in q s V _ (u.obj (Fin.last 1)).property) (t k)) -
      ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom
        (show (sP (KS q s {V})).A.obj (u.obj 0) from liftV (u.obj 0).obj (ks_in q s V _ (u.obj 0).property) (t k)) -
    (((sP (KS q s {V})).A.map (σ (u.obj (Fin.last 1)))).hom (ε (t k)) -
      ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (((sP (KS q s {V})).A.map (σ (u.obj 0))).hom (ε (t k))) +
      ((show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from liftV (u.obj (Fin.last 1)).obj (ks_in q s V _ (u.obj (Fin.last 1)).property) (t k)) -
        ((sP (KS q s {V})).A.map (σ _)).hom (ε (t k)) -
       ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom
        ((show (sP (KS q s {V})).A.obj (u.obj 0) from liftV (u.obj 0).obj (ks_in q s V _ (u.obj 0).property) (t k)) -
          ((sP (KS q s {V})).A.map (σ _)).hom (ε (t k))))) = 0
  rw [map_sub]
  ring
end GlobalTheory.CompanionTheory.ConeTopChart
