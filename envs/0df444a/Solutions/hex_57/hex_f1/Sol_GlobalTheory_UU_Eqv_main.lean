-- Prove2me | solution 1 for GlobalTheory.UU.Eqv.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:09:17.612686+00:00
-- url     : https://prove2.me/submissions/065302e1-41f0-4256-b05c-ea74f32b1037

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RedIffReduction
import Definitions.hex_58.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsZeroOfRed
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansionsStatement
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaAction
import Theorems.hex_7a.hex_af.Thm_GlobalTheory_UU_Eqv_mem_of_nonempty
import Theorems.hex_69.hex_44.Thm_GlobalTheory_UU_Eqv_isAdd_of_pull
import Theorems.hex_ec.hex_40.Thm_GlobalTheory_UU_Eqv_pull_eq_of_isAdd
import Theorems.hex_3b.hex_47.Thm_GlobalTheory_UU_Eqv_liftK_fst
import Theorems.hex_53.hex_8f.Thm_GlobalTheory_UU_Eqv_liftK_mul
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_GtCount_card_gtTors
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_aa.hex_14.Thm_GlobalTheory_T_torsionTranslation_acts_on_expansions
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_76.hex_92.Thm_GlobalTheory_UU_RedAdd_main
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_UU_RedOnto_main
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_UU_Transl_main
import Theorems.hex_8d.hex_13.Thm_GlobalTheory_torsion_points_integral
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Eqv
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UU.Eqv
theorem _root_.solution : Laws → Laws2 → (AllPre fun {V} _ _ _ {D} {A} {_} _ _ U => ∀ N : ℕ, 1 ≤ N → ∃ m : {g : GtPtF D (Kbar V) // GtTors D N g} → (TFK (R := V) (Kbar V) ⟶ A.A), Function.Injective m ∧ (∀ g, U.Acts (Kbar V) N 0 g.1 (m g)) ∧ ∀ g g' g'', GtPtF.IsAdd g.1 g'.1 g''.1 → m g'' = m g * m g') := by
  intro hL hL2 V _ _ _ hV D A G _ _ U N hN
  classical
  have := hV.1
  have := hV.2.2
  have : CharZero (Kbar V) := algebraRat.charZero _
  have hN0 : N ≠ 0 := by omega
  have hfin : Finite {g : GtPtF D (Kbar V) // GtTors D N g} :=
    Nat.finite_of_card_ne_zero (by
      rw [(GlobalTheory.GtCount.card_gtTors hL hL2 V D (Kbar V) N (Nat.cast_ne_zero.2 hN0)).1]
      exact pow_ne_zero _ hN0)
  have hs : {g : GtPtF D (Kbar V) | GtTors D N g}.Finite := hfin
  obtain ⟨W, _, _, _, φ, hW, hg⟩ := GlobalTheory.torsion_points_integral V hV D N hN hs.toFinset fun g h => hs.mem_toFinset.1 h
  have := hW.1
  have := hW.2.2.1
  have : IsReduced (TA V W).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of W)))
  have hd := mem_of_nonempty φ
  choose x hx hxu using GlobalTheory.UU.RedOnto.main V hV D A G U W hW
  have add := fun g g' g'' => GlobalTheory.UU.RedAdd.main hL.globalFns V hV D A G U W hW _ _ _ g g' g'' (hx g) (hx g') (hx g'')
  choose i ip ih using fun g : {g : GtPtF D (Kbar V) // GtTors D N g} => hg g.1 (hs.mem_toFinset.2 g.2)
  have := U.gen_hom
  have := U.semi.separated
  obtain ⟨z⟩ : Nonempty (TF (R := V) (Kbar V)).left := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Kbar V))⟩
  have dom : IsDominant φ.left := ⟨dense_iff_inter_open.2 fun U hU hne => ⟨φ.left z, hd z ⟨U, hU⟩ hne, z, rfl⟩⟩
  refine ⟨fun g => liftK (φ ≫ x (i g)) ≫ U.gen.hom, fun g g' e => ?_, fun g => ?_, fun g g' g'' h => ?_⟩
  · have e₁ : liftK (φ ≫ x (i g)) = liftK (φ ≫ x (i g')) := (cancel_mono U.gen.hom).1 e
    have e₂ : φ.left ≫ (x (i g)).left = φ.left ≫ (x (i g')).left :=
      (liftK_fst _).symm.trans ((congrArg (fun q => q.left ≫ pullback.fst G.hom (jK V)) e₁).trans (liftK_fst _))
    have e₃ : x (i g) = x (i g') := Over.OverMorphism.ext
      (ext_of_isDominant_of_isSeparated G.hom ((Over.w _).trans (Over.w _).symm) φ.left e₂)
    obtain ⟨o, -, ho⟩ := ih g
    have o1 : x o = 1 := (add o o o).2.2 ho
    exact Subtype.ext (pull_eq_of_isAdd ((add (i g) o (i g)).1.1 (by rw [o1, _root_.mul_one]))
      ((add (i g) o (i g')).1.1 (by rw [o1, _root_.mul_one, e₃])) (ip g) (ip g'))
  · refine GlobalTheory.T.torsionTranslation_acts_on_expansions hL hL2 V hV D A G U W hW (Kbar V) φ N hN (x (i g)) (i g) g.1 _ ?_ (hx _) (ip g) ?_
    · obtain ⟨o, ⟨gs, h₀, hs, rfl⟩, ho⟩ := ih g
      have key : ∀ n (hn : n < N + 1), x (gs ⟨n, hn⟩) = x (i g) ^ n := by
        intro n
        induction n with
        | zero => exact fun _ => ((add (gs 0) (gs 0) (gs 0)).2.2 h₀).trans (pow_zero _).symm
        | succ n ihn =>
          exact fun hn => ((add _ _ _).1.2 (hs ⟨n, by omega⟩)).trans
            ((congrArg (· * x (i g)) (ihn (by omega))).trans (pow_succ _ _).symm)
      exact (key N (Nat.lt_succ_self N)).symm.trans ((add _ (i g) (i g)).2.2 ho)
    · show (liftK (φ ≫ x (i g)) ≫ U.gen.hom).left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK V) = _
      rw [← Category.assoc, ← Over.comp_left, Category.assoc, U.gen.hom_inv_id, Category.comp_id]
      exact liftK_fst _
  · have e : x (i g'') = x (i g) * x (i g') := (add _ _ _).1.2 (isAdd_of_pull hd (ip g) (ip g') (ip g'') h)
    show liftK (φ ≫ x (i g'')) ≫ U.gen.hom = _
    rw [e, MonObj.comp_mul, liftK_mul, MonObj.mul_comp]
end GlobalTheory.UU.Eqv
