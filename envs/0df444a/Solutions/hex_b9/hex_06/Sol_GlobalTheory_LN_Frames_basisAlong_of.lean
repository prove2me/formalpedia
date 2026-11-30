-- Prove2me | solution 1 for GlobalTheory.LN.Frames.basisAlong_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:07:32.431475+00:00
-- url     : https://prove2.me/submissions/3c14f362-7b0f-425e-9722-a730695918ca

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Theorems.hex_2c.hex_92.Thm_GlobalTheory_LN_Frames_mem_chart
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.LN.Frames
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Frames
theorem _root_.solution (hA : A.IsLB) {T T' : Over Z} (h : T' ⟶ T) {i : A.ι} (hi : ∀ t, T'.hom t ∈ A.U i)
    (hb : Function.Bijective (fst T' G).left.appTop.hom) {e} (he : IsChartFrame G A N T i e) :
    BasisAlong G (A.pull G.hom) N h (fun _ : Fin 1 => e) := by
  intro s
  have hL : (A.pull G.hom).IsLB := LB.isLB_linComb hA _ _
  have le : (⊤ : (T' ⊗ G).left.Opens) ≤
      LB.wchart (A.pull G.hom) (fun _ : Fin 1 => (snd T' G).left) (fun _ _ => i) := fun y _ =>
    Set.mem_iInter.2 fun _ => mem_pull.2 (mem_chart G A hi (𝟙 _) y)
  have gv : ∀ (c : Γ(T'.left, ⊤)) (y : (T' ⊗ G).left),
      gs (fst T' G).left y ⊤ c = gs (𝟙 _) y ⊤ ((fst T' G).left.appTop.hom c) := fun c y =>
    ((gs_pull (𝟙 _) (fst T' G).left y ⊤ trivial c).trans (by rw [Category.id_comp])).symm
  obtain ⟨c, hc⟩ := hb.2 (((T' ⊗ G).left.presheaf.map (homOfLE le).op).hom (s.f (fun _ _ => i)))
  have H : Lin G (A.pull G.hom) N h (fun _ : Fin 1 => e) (fun _ => c) s := by
    intro y J hJ
    rw [Fin.sum_univ_one, he.pull G A N h y J hJ, gv, hc, mul_comm]
    refine (sec_trans s (𝟙 _) y (hJ.mem (fun _ : Fin 1 => (snd T' G).left) (𝟙 _)) (le (show y ∈ (⊤ : (T' ⊗ G).left.Opens) from trivial))).trans
      (congrArg₂ (· * ·) (congrArg Units.val ?_) (gs_res (𝟙 _) y le trivial _).symm)
    unfold ReciprocityTheory.ChartRestriction.G.Geo.Tor.trF
    rw [Fin.prod_univ_one, gm_pull_g A G.hom (𝟙 _ ≫ (snd T' G).left) y _ _ (hJ _)
      (mem_pull.2 (mem_chart G A hi (𝟙 _) y)), zpow_natCast, Category.assoc]
  refine ⟨fun _ => c, H, fun c' H' => funext fun k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine hb.1 (fn_ext fun y _ => ?_)
  choose J hJ using fun χ : (T' ⊗ G).left ⟶ G.left => exists_chart hL (χ y)
  have e1 := (H' y J hJ).symm.trans (H y J hJ)
  rw [Fin.sum_univ_one, Fin.sum_univ_one, he.pull G A N h y J hJ, Units.mul_left_inj, gv, gv] at e1
  exact e1
end GlobalTheory.LN.Frames
