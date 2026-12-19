-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.h1_lift_of_firstChern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:39:29.197492+00:00
-- url     : https://prove2.me/submissions/72f35097-2171-487f-a3ec-72f3017277a4

import Mathlib
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Theorems.hex_c4.hex_76.Thm_CrystallineSemistableComparison_HT_firstChern_family_exists
import Theorems.hex_c7.hex_15.Thm_CrystallineSemistableComparison_E_Main_liftEx
import Theorems.hex_15.hex_6b.Thm_CrystallineSemistableComparison_R_forE
import Theorems.hex_19.hex_10.Thm_GlobalTheory_CompanionTheory_LineLift_liftEx
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_c6.hex_85.Thm_CrystallineSemistableComparison_HT_two_cls
import Theorems.hex_a5.hex_4b.Thm_CrystallineSemistableComparison_HT_coc_eq
import Theorems.hex_4e.hex_c6.Thm_CrystallineSemistableComparison_HT_isFirstChernJ_lift_cocycle
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_db.hex_b2.Thm_CrystallineSemistableComparison_HT_res_id_inj
import Theorems.hex_bf.hex_f8.Thm_CrystallineSemistableComparison_HT_tCo_eq

/- Private copy of CrystallineSemistableComparison.HT.firstChern_restriction_cocycle with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X} (n : ℕ)
namespace CrystallineSemistableComparison.HT
private theorem _root_.CrystallineSemistableComparison.HT.firstChern_restriction_cocycle (ht : TFil l) (x : H (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).fn 2)
    (hx : constant_weight_sum_bound.IsFirstChernClassDividedPower (q := q) (b := B.bs l false n) (ht := rfl) (κ := B.κb κ false n) D ((base l).cris n) (l * n) x)
    (Λ : E.Lift G D) (y : MH (PX q κ) n 2) (z : Cn (G ⋙ modF (AcrEl (PX q κ) n)) 2) (hz : d _ 2 z = 0)
    (hΛ : Λ.IsCoc n ((tA l ^ 1 : Acris l) • z)) (hy : (cx _).cls z hz = (Mor.restrict (modF (AcrEl (PX q κ) n)) G).pull 2 y) :
    (Mor.restrict (TT ((B.schFn q).pt κ) 1 n).fn G).pull 2 ((βMorF (B.schFn q) κ 1 n).pull 2 x) =
      (Mor.restrict (TT ((B.schFn q).pt κ) 1 n).fn G).pull 2 ((tMor ht ((B.schFn q).pt κ) 1 n).pull 2 y) :=
  two_cls (B.βMor (B.schFn q) κ false n) (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1) (TT ((B.schFn q).pt κ) 1 n) _
    (tA l ^ 1) _ G x ((GlobalTheory.CompanionTheory.FirstChernComparison.lam false n Λ).coc ((base l).cris n) (l * n)) (isFirstChernJ_lift_cocycle n x hx Λ) z hz y hy
    (coc_eq n Λ _ hΛ)
end CrystallineSemistableComparison.HT
end
end

/- Private copy of CrystallineSemistableComparison.HT.firstChern_class_general with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
private theorem _root_.CrystallineSemistableComparison.HT.firstChern_class_general (ht : TFil l) {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* OC l)
    (D : E.LineData X) (n : ℕ) (x : H (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).fn 2)
    (hx : constant_weight_sum_bound.IsFirstChernClassDividedPower (q := q) (b := B.bs l false n) (ht := rfl) (κ := B.κb κ false n) D ((base l).cris n) (l * n) x)
    (Λ : E.Lift (q := q) (κ := κ) (𝟭 _) D) (y : MH (PX q κ) n 2) (z : Cn (𝟭 _ ⋙ modF (AcrEl (PX q κ) n)) 2) (hz : d _ 2 z = 0)
    (hΛ : Λ.IsCoc n (E.tCo (𝟭 _) n 2 z)) (hy : (cx _).cls z hz = (Mor.restrict (modF (AcrEl (PX q κ) n)) (𝟭 _)).pull 2 y) :
    (βMorF (B.schFn q) κ 1 n).pull 2 x = (tMor ht ((B.schFn q).pt κ) 1 n).pull 2 y :=
  res_id_inj _ 2 _ _ (firstChern_restriction_cocycle n ht x hx Λ y z hz ((congrArg (Λ.IsCoc n) (tCo_eq n z)).mp hΛ) hy)
end CrystallineSemistableComparison.HT
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (ht : TFil l) {e : E.EtFam l K} (he : EtP e) : ∀ (M : Model l K) (D : E.LineData M.X), Etale D.f →
    sSup (Pb.𝒱D D) = ⊤ → ∀ (r : E.Roots l) (v : M.T 2), IsEtaleFirstChernUntwisted r D v → ∃ x, IsFirstChernClassInFamily D x ∧ IsLift ht e 1 v x :=
  fun M D hf hD r v hv => (firstChern_family_exists M D hD).elim fun x hx =>
    ((E.Main.liftEx l (R.forE l) _ M.X M.p (okToOC l K) _ (𝟭 _) D).2 hf).elim fun Λ =>
      ⟨x, hx.1, hx.2, fun n => (he.c1 M D r v hv _ (𝟭 _) Λ n).elim fun z h => h.elim fun hz h' =>
        firstChern_class_general ht M.p (okToOC l K) D n (x n) (hx.1 n) Λ (e M n 2 (v.lev n)) z hz h'.1 h'.2⟩
end CrystallineSemistableComparison.HT
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] solution
