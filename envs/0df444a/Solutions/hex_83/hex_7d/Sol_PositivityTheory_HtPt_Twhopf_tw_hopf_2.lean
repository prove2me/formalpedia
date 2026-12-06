-- Prove2me | solution 2 for PositivityTheory.HtPt.Twhopf.tw_hopf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:02.15452+00:00
-- url     : https://prove2.me/submissions/564e1682-0eba-44a2-be46-4ba0e5bf9b48

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_04.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFinitePartMulConstant
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_41.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfMain
import Theorems.hex_29.hex_ac.Thm_PositivityTheory_HtPt_Twhopf_liftHom_left
import Theorems.hex_5b.hex_ed.Thm_PositivityTheory_HtPt_Twhopf_finite_levGrp
import Theorems.hex_8a.hex_9d.Thm_PositivityTheory_HtPt_Twhopf_lev_nsmul
import Theorems.hex_f7.hex_49.Thm_PositivityTheory_HtPt_Twhopf_lev_pow_self
import Theorems.hex_fd.hex_2e.Thm_PositivityTheory_HtPt_Twhopf_lev_surj
import Theorems.hex_6b.hex_7f.Thm_PositivityTheory_HtPt_Twhopf_level
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_ca.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_BT_LateralTheory_exists_pt_of_section
import Theorems.hex_d8.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_BT_LateralTheory_section_ext
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_24.hex_a5.Thm_PositivityTheory_HtPt_Twhopf_padic_alg
import Theorems.hex_e3.hex_80.Thm_PositivityTheory_HtPt_Twhopf_points_div
import Theorems.hex_5b.hex_a1.Thm_PositivityTheory_HtPt_Twhopf_prime_eq_bot_or_max
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Twhopf
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] [IsLocalRing O] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) (y : Spec (CommRingCat.of O) ⟶ S) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (X : TorsTower p G y La), ∃ (U : ∀ n, (X.Γ n).G.left.Opens) (H : ∀ n, Subgroup (LevGrp La p n)), (∀ n, (X.Γ n).IsFinOpenSub (U n)) ∧ (∀ n (g : (X.Γ n).G.left), (X.Γ n).G.hom g = IsLocalRing.closedPoint O → g ∈ U n) ∧ (∀ n t, t ∈ H n ↔ ∀ z, ((X.Γ n).pt t).left z ∈ U n) ∧ (∀ n, IsHopfOrder ((X.Γ n).btOrder ⊤)) ∧ (∀ n, IsHopfOrder (resOrder (H n).subtype ((X.Γ n).btOrder ⊤))) ∧ (∀ n, (X.Γ n).btOrder ⊤ = indOrder (H n).subtype (resOrder (H n).subtype ((X.Γ n).btOrder ⊤))) ∧ (∀ n (a : La), lev p n a ∈ H n ↔ lev p (n + 1) (p • a) ∈ H (n + 1)) ∧ ∀ n (a : La), lev p n a ∈ H n → ∃ b : La, lev p (n + 1) b ∈ H (n + 1) ∧ lev p n b = lev p n a := by
  intro p hpp C _ _ _ v O _ _ _ _ hv hp hO S _ G _ _ hG y La _ _ _ X
  obtain ⟨-, hH, hN, hV, hA, -⟩ := padic_alg p C v O hv hp hO
  have hR := prime_eq_bot_or_max C v O hv
  have hfin := finite_levGrp p La
  choose U H h1 h2 h3 h4 h5 h6 h7 using fun n => level hR (X.Γ n)
  let Y := 𝟙_ (Over (Spec (CommRingCat.of O)))
  have pow : ∀ n (σ : Y ⟶ (X.Γ n).G) (t : LevGrp La p n) (k : ℕ), toUnit (genPt O) ≫ σ = (X.Γ n).pt t →
      toUnit (genPt O) ≫ σ ^ k = (X.Γ n).pt (t ^ k) := fun n σ t k h => by
    rw [MonObj.comp_pow, h, map_pow]
  refine ⟨U, H, h1, h2, h3, h4, h5, h6, fun n a => ?_, fun n a ha => ?_⟩
  · rw [h7, h7]
    constructor
    · rintro ⟨σ, hσ⟩
      have e1 : liftHom (X.tors n) Y σ ^ p ^ n = 1 := ((X.tors n).kernel Y _).2 ⟨σ, rfl⟩
      obtain ⟨τ, hτ⟩ := ((X.tors (n + 1)).kernel Y (liftHom (X.tors n) Y σ)).1 (by rw [pow_succ, pow_mul, e1, one_pow])
      refine ⟨τ, (X.tors (n + 1)).inj _ _ _ ?_⟩
      rw [← X.compat, ← hσ, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hτ, liftHom_left]
    · rintro ⟨τ, hτ⟩
      have e0 : τ ^ p ^ n = 1 := by
        apply LateralTheory.section_ext
        rw [pow _ _ _ _ hτ, lev_nsmul, ← pow_mul, ← pow_succ', lev_pow_self, map_one, MonObj.comp_one]
      have e1 : liftHom (X.tors (n + 1)) Y τ ^ p ^ n = 1 := by rw [← map_pow, e0, map_one]
      obtain ⟨σ, hσ⟩ := ((X.tors n).kernel Y _).1 e1
      refine ⟨σ, (X.tors n).inj _ _ _ ?_⟩
      rw [X.compat, ← hτ, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hσ, liftHom_left]
  · obtain ⟨σ, hσ⟩ := (h7 _ _).1 ha
    have e1 : liftHom (X.tors n) Y σ ^ p ^ n = 1 := ((X.tors n).kernel Y _).2 ⟨σ, rfl⟩
    obtain ⟨c, hc⟩ := points_div O S G hG (Y.hom ≫ y) p hpp.out.one_le (liftHom (X.tors n) Y σ)
    obtain ⟨τ, hτ⟩ := ((X.tors (n + 1)).kernel Y c).1 (by rw [pow_succ', pow_mul, hc, e1])
    obtain ⟨t, ht⟩ := LateralTheory.exists_pt_of_section _ τ
    obtain ⟨b, rfl⟩ := lev_surj p (n + 1) t
    refine ⟨b, (h7 _ _).2 ⟨τ, ht⟩, ?_⟩
    have e2 : liftHom (X.tors (n + 1)) Y τ = c := Over.OverMorphism.ext hτ
    have e3 : (τ ^ p).left ≫ X.i (n + 1) = σ.left ≫ X.i n := by
      rw [← liftHom_left (X.tors (n + 1)), map_pow, e2, hc, liftHom_left]
    have e4 : (X.Γ n).pt (lev p n b) = (X.Γ n).pt (lev p n a) := by
      refine (X.tors n).inj _ _ _ ?_
      rw [X.compat, lev_nsmul, ← pow _ _ _ p ht, ← hσ, Over.comp_left, Over.comp_left, Category.assoc,
        Category.assoc, e3]
    exact (X.Γ n).pt_inj _ _ default default (by rw [e4])
end PositivityTheory.HtPt.Twhopf
