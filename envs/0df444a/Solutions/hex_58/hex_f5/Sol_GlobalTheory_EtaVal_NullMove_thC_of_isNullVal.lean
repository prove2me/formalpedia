-- Prove2me | solution 1 for GlobalTheory.EtaVal.NullMove.thC_of_isNullVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:34.715871+00:00
-- url     : https://prove2.me/submissions/585f3fd5-3acb-486e-8c6c-9eb8c050327f

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormalisedThetaConstantOfUniversalOriginValue
import Theorems.hex_47.hex_25.Thm_GlobalTheory_EtaVal_NullMove_pmaps_of_stalks
import Theorems.hex_df.hex_f0.Thm_GlobalTheory_EtaVal_NullMove_eSec_comm
import Theorems.hex_d1.hex_a8.Thm_GlobalTheory_EtaVal_NullMove_exists_move
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_AbLaw_FromCube_kerPow
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaVal GlobalTheory.EtaVal.NullMove
open GlobalTheory.TranslMove GlobalTheory.VVRank
namespace GlobalTheory.EtaVal.NullMove
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (R : Type) [CommRing R] [IsDomain R] [CharZero R] (x : Sp (FractionRing R) ⟶ Xo.X) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (Φ : Fib Xo x A) (F : Type) [Field F] [Algebra (FractionRing R) F] [Algebra c.F F] (z : FrPt Xo c F), z.x = spMap (algebraMap (FractionRing R) F) ≫ x → ∀ th : GlobalTheory.UT.SecA A F 1, Φ.SecTie z.x z.s th → ∀ (m : ℕ), Odd m → ∀ (p : ptO Xo z.x ⟶ Xo.univ.t.G) (p' : TFK (R := R) F ⟶ A.A) (w : F), p ^ (m ^ 2) = 1 → p'.left ≫ Φ.φ = p.left → IsNullVal Xo c m z p w → ∃ t, GlobalTheory.UT.ThC A Φ.ρ m th p' t w := by
  intro E _ _ _ H Dw l Xo c R _ _ _ x A Φ F _ _ _ z hz th hth m _ p p' w _ hp hw
  obtain ⟨F₀, hV, hv⟩ := hw
  have := A.isAb.comm
  have hc : (fst (TFK (R := R) F) A.A).left ≫ z.x =
      ((snd (TFK (R := R) F) A.A).left ≫ Φ.φ) ≫ Xo.univ.t.G.hom := by
    rw [Category.assoc, Φ.cart.1.w, ← Category.assoc, Over.w (snd (TFK (R := R) F) A.A),
      ← Over.w (fst (TFK (R := R) F) A.A), hz, Category.assoc]
    rfl
  let Ψ : (TFK (R := R) F ⊗ A.A).left ⟶ (ptO Xo z.x ⊗ Xo.univ.t.G).left := pullback.lift _ _ hc
  have h₁ : Ψ ≫ (fst (ptO Xo z.x) Xo.univ.t.G).left = (fst (TFK (R := R) F) A.A).left := pullback.lift_fst _ _ _
  have h₂ : Ψ ≫ (snd (ptO Xo z.x) Xo.univ.t.G).left = (snd (TFK (R := R) F) A.A).left ≫ Φ.φ := pullback.lift_snd _ _ _
  have hs : SecRel (G := Xo.univ.t.G) (T₀ := ptO Xo z.x) (a := 1) Φ.ω Ψ z.s th := fun Z r y J₀ J hJ₀ hJ => by
    have e : (r ≫ Ψ) ≫ (snd (ptO Xo z.x) Xo.univ.t.G).left = (r ≫ (snd (TFK (R := R) F) A.A).left) ≫ Φ.φ := by
      rw [Category.assoc, h₂, Category.assoc]
    have a := hth.2 Z r (r ≫ Ψ) (e.trans (Category.assoc _ _ _)) (by rw [Category.assoc, h₁]) y J J₀ hJ hJ₀
    rw [zpow_one]
    unfold TranslMove.wv
    rw [← e]
    exact a
  obtain ⟨t, α, s₁, θ, h⟩ := exists_move Φ.cart (T := TFK (R := R) F) (T₀ := ptO Xo z.x) (τ := 𝟙 (Sp F)) A.isLB Φ.ωgen
    (h₁.trans (Category.comp_id _).symm) h₂
    (pmaps_of_stalks Xo.univ.t.PP.isLB A.isLB (eSec_comm Φ.cart) Φ.rig) m
    (fun θ => pt_pow_eq_one GlobalTheory.firstFiveLaws.1.kerPow A (m ^ 2) (Nat.cast_pow m 2).symm θ) hs
    ((Category.id_comp _).trans hp.symm) hV hv (Nat.cast_pow m 2).symm
  exact ⟨t, α, s₁, θ, h⟩
end GlobalTheory.EtaVal.NullMove
