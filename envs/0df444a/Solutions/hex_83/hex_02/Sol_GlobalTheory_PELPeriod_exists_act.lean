-- Prove2me | solution 1 for GlobalTheory.PELPeriod.exists_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:29:26.041723+00:00
-- url     : https://prove2.me/submissions/2f361019-f4dd-4e11-bd27-8ca377053eaa

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_bb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreAct
import Definitions.hex_ab.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointBaseChange
import Theorems.hex_11.hex_b1.Thm_GlobalTheory_PELPeriod_adjoint_baseChange
import Theorems.hex_2c.hex_ab.Thm_GlobalTheory_FibreAct_exists_lift_act
import Theorems.hex_30.hex_15.Thm_GlobalTheory_FibreAct_isGrpPullback_of_iso
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.PELPeriod
namespace GlobalTheory.PELPeriod
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {o : Type}
    [CommRing o] {g k : ℕ} {J : Type} {b : TBase o k} {em : o →+* ℂ} {a : J → 𝓞 E}
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La} {ρ : o} {t : TObj g k J b (spMap em)} (h : PELClass D a bas ρ em t) :
    ∃ act : OAct (𝓞 E) t.pol.A, (∀ j, act.act (a j) = t.act j) ∧ DetCond D act (𝟙 (Sp ℂ)) (em ρ) ∧
      (∀ c, LBIso (cubeLB t.pol.A ![fst t.pol.A t.pol.A ≫ act.act c, snd t.pol.A t.pol.A] t.pol.L)
        (cubeLB t.pol.A ![fst t.pol.A t.pol.A, snd t.pol.A t.pol.A ≫ act.act (H.bar c)] t.pol.L)) ∧
      ∃ I : TateIso D ℂ (Over.mk (𝟙 (Sp ℂ)) ⟶ t.pol.A) (fun c y => y ≫ act.act c)
          (fun n y y' c => Out.WeilIs t.pol.A t.pol.L n y y' (unitOn c)),
        (I.ζ k : ℂ) = em b.ζ ∧ ∀ i, (I.ev k (bas (Pi.single i 1))).left = (t.pt i).left := by
  obtain ⟨τ, φ, hφ, hL, hj, hd⟩ := h
  haveI := hφ
  haveI := t.ab.comm
  have hi : IsGrpPullback t.A τ.G (𝟙 _) φ.inv.left := GlobalTheory.FibreAct.isGrpPullback_of_iso φ.inv
  have e₁ : φ.inv.left ≫ φ.hom.left = 𝟙 _ := by rw [← Over.comp_left, φ.inv_hom_id, Over.id_left]
  have hL' : LBIso t.L (τ.PP.L.pull φ.inv.left) :=
    LBIso.chartPull (chartPullSec t.L _ _ e₁) (chartPullPull τ.PP.L _ _ rfl) hL.symm
  obtain ⟨act, hact⟩ := GlobalTheory.FibreAct.exists_lift_act hi τ.act
  have hact' : ∀ c, act.act c ≫ φ.inv = φ.inv ≫ τ.act.act c := fun c => Over.OverMorphism.ext (hact c)
  have hact'' : ∀ c, τ.act.act c ≫ φ.hom = φ.hom ≫ act.act c := fun c => by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← hact', Category.assoc, φ.inv_hom_id, Category.comp_id]
  obtain ⟨hdet, I, hζ, hpt⟩ := hd ℂ (𝟙 _) em (Category.id_comp _)
  refine ⟨act, fun j => ?_, fun σ => ?_, fun c => ?_, ?_⟩
  · exact (cancel_epi φ.hom).1 ((hact'' _).symm.trans (hj j))
  · have L : ∀ n, LieMult act (𝟙 _) σ n ↔ LieMult τ.act (𝟙 _) σ n := fun n => by
      rw [GlobalTheory.LiePull.lieMult_pull _ _ _ _ _ _ _ _ _ hi hact ℂ _ σ n, Category.comp_id]
    exact ⟨fun hs => (L _).2 ((hdet σ).1 hs), fun hs => (L _).2 ((hdet σ).2 hs)⟩
  · exact adjoint_baseChange τ.PP.isLB t.isLB hi hL' (hact c) (hact _) (τ.adj c)
  · let ψ : (Over.mk (𝟙 (Sp ℂ)) ⟶ τ.G) ≃* (Over.mk (𝟙 (Sp ℂ)) ⟶ t.A) :=
      { toFun := fun y => y ≫ φ.hom
        invFun := fun y => y ≫ φ.inv
        left_inv := fun y => by simp
        right_inv := fun y => by simp
        map_mul' := fun y y' => MonObj.mul_comp _ _ _ }
    have W : ∀ (s : Sp ℂ ⟶ Sp ℂ), 𝟙 (Sp ℂ) ≫ 𝟙 (Sp ℂ) = s → ∀ (n : ℤ) (x y : Over.mk (𝟙 (Sp ℂ)) ⟶ t.A)
        (x₀ y₀ : Over.mk s ⟶ τ.G) (c : Γ(Sp ℂ, ⊤)ˣ), x₀.left = x.left ≫ φ.inv.left →
        y₀.left = y.left ≫ φ.inv.left → Out.WeilIs τ.G τ.PP.L n x₀ y₀ c → Out.WeilIs t.A t.L n x y c := by
      rintro _ rfl n x y x₀ y₀ c hx hy
      exact (GlobalTheory.weilIs_grpPullback_of_comm _ _ τ.G t.A _ _ _ _ τ.PP.isLB t.isLB hi hL' (Over.mk (𝟙 _)) n x y
        x₀ y₀ c hx hy).2
    have hψ : ∀ y : Over.mk (𝟙 (Sp ℂ)) ⟶ τ.G, y.left = (ψ y).left ≫ φ.inv.left := fun y => by
      show y.left = ((y ≫ φ.hom) ≫ φ.inv).left
      simp
    refine ⟨tateIsoMap I ψ (fun c y => ?_) (fun n y y' c => W _ (Category.id_comp _) n _ _ y y' _ (hψ y) (hψ y')),
      hζ, fun i => ?_⟩
    · show (y ≫ τ.act.act c) ≫ φ.hom = (y ≫ φ.hom) ≫ act.act c
      rw [Category.assoc, hact'', Category.assoc]
    · exact (congrArg (fun z => z.left) (hpt i)).trans (Category.id_comp _)
end GlobalTheory.PELPeriod
