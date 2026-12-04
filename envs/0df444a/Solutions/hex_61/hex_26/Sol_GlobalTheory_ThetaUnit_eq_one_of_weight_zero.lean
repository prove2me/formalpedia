-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.eq_one_of_weight_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:09.343151+00:00
-- url     : https://prove2.me/submissions/837b32cf-678f-48cc-997e-881f96b0e7f9

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_f2.hex_87.Thm_GlobalTheory_ThetaUnit_secIsMul_iff
import Theorems.hex_73.hex_71.Thm_GlobalTheory_ThetaUnit_exists_group_pt
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_30.hex_a3.Thm_GlobalTheory_ThetaUnit_mem_of_cst_eq_zero
import Theorems.hex_54.hex_f9.Thm_GlobalTheory_ConstFam_expandsAt_add
import Theorems.hex_e5.hex_6e.Thm_GlobalTheory_ConstFam_expandsAt_smul
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_GermDiv_cst_zero
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_d8.hex_fe.Thm_GlobalTheory_WeightDvd_dvd_on_group
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ThetaUnit
theorem _root_.solution [IsNoetherianRing R] (hI : I ≤ maximalIdeal R) (U : UnifPre I D A G)
    {σ σ' : SecOver G.hom (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)))}
    {f f' : ∀ α, SecBMod D.toPre 1 α} (hE : ∀ e, U.ExpandsAt e 1 σ f) (hE' : ∀ e, U.ExpandsAt e 1 σ' f')
    (h : f' 0 = f 0) (h0 : ∃ x, D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus (f 0)) {b : R}
    (hb : σ' = b • σ) : b = 1 := by
  obtain ⟨x, hx, hn⟩ := h0
  have := U.smooth
  have key : ∀ e, 1 - b ∈ I ^ (e + 1) := fun e => by
    obtain ⟨y, rfl⟩ := exists_group_pt hI U e x hx
    have hc : pGl U e ≫ D.toPre.P.A.hom = (thickObj R I e G).hom ≫ spMap (Ideal.Quotient.mk (I ^ (e + 1))) :=
      Over.w (U.gt e).pG
    obtain ⟨J, hJ⟩ := exists_good' D.toPre.P.isLB y
    have hE₀ := expandsAt_add U (hE' e) (expandsAt_smul U (-b) (hE e))
    have h₁ := WeightDvd.dvd_on_group U e 1 0 _ σ _ ((secIsMul_iff _ _ _ _).2
      (by rw [hb, ← add_smul, add_neg_cancel])) hE₀ 0 y J hJ
    have h₂ : (f' + (-b) • f) 0 = (1 - b) • f 0 := by
      rw [Pi.add_apply, Pi.smul_apply, h, sub_smul, one_smul, neg_smul, sub_eq_add_neg]
    rw [h₂, GermDiv.cst_zero, zero_dvd_iff, sval_of_secIsMul ((secIsMul_iff _ _ _ _).2 rfl) _ y hJ,
      (isUnit_sval (f 0) (pGl U e) y hn hJ).mul_left_eq_zero, hc] at h₁
    have : Flat (thickObj R I e G).hom := inferInstanceAs (Flat (pullback.snd G.hom (thick R I e)))
    exact mem_of_cst_eq_zero _ y ((congrArg (fun q => q y) hc).symm.trans hx) h₁
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing I (fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hI)))
  have : 1 - b ∈ (⊥ : Ideal R) := hbot ▸ Ideal.mem_iInf.2 fun n => Ideal.pow_le_pow_right (Nat.le_succ n) (key n)
  exact (sub_eq_zero.1 this).symm
end GlobalTheory.ThetaUnit
