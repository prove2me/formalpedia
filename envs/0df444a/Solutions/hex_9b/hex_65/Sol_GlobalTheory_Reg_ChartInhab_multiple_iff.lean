-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.multiple_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:46:22.493708+00:00
-- url     : https://prove2.me/submissions/9e4e5ae1-6c20-4178-b12a-9fb4decee793

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_Reg_ChartInhab_toGx_fst
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_Reg_ChartInhab_exists_inv
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_Reg_ChartInhab_le_toGx
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartInhab
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} (m : SABMap G Xo.univ.t x)
variable {w : LB.Iso G.PP.L (Xo.univ.t.PP.L.pull m.φ)}
namespace GlobalTheory.Reg.ChartInhab
theorem _root_.solution {s s' : LB.Sec (PPx x)} {τ τ' : LB.Sec G.PP.L} (h₁ : SecRel m w s τ) (h₂ : SecRel m w s' τ')
    (a : V) : (∀ i, s'.f i = scal x a i * s.f i) ↔ ∀ k, τ'.f k = constFn G.G.hom _ a * τ.f k := by
  obtain ⟨h, hφ, hh, hg, h0g⟩ := exists_inv m
  constructor
  · intro ha k
    refine fn_ext fun y hy => ?_
    obtain ⟨j, hj⟩ := exists_chart Xo.univ.t.PP.isLB (m.φ y)
    have mg : (𝟙 _ ≫ toGx m) y ∈ (PPx x).U (fun _ => j) := le_toGx m j hj
    have e1 := h₂ _ (𝟙 _) y j k hj hy
    have e2 : gs (𝟙 _ ≫ toGx m) y _ (s'.f (fun _ => j)) =
        cst (𝟙 _ ≫ G.G.hom) y a * ((gw w (𝟙 _) y j k).val * gs (𝟙 _) y _ (τ.f k)) := by
      rw [ha (fun _ => j), gs_mul _ y _ mg]
      refine congrArg₂ (· * ·) ?_ (h₁ _ (𝟙 _) y j k hj hy)
      exact (gs_constFn (fst (Over.mk x) Xo.univ.t.G).left _ _ y mg a).trans (by rw [Category.assoc, toGx_fst])
    rw [gs_mul _ y _ hy, gs_constFn _ _ _ y hy]
    rw [e1, mul_left_comm] at e2
    exact (Units.mul_right_inj _).1 e2
  · intro ha (i : Fin 1 → Xo.univ.t.PP.L.ι)
    obtain ⟨j, rfl⟩ : ∃ j, i = fun _ => j := ⟨i 0, funext fun k => congrArg i (Subsingleton.elim k 0)⟩
    refine fn_ext fun y hy => ?_
    have mφ : m.φ ((𝟙 _ ≫ h) y) ∈ Xo.univ.t.PP.L.U j :=
      (congrArg (fun q => q y ∈ Xo.univ.t.PP.L.U j)
        (by rw [Category.id_comp, hφ] : (𝟙 _ ≫ h) ≫ m.φ = (snd (Over.mk x) Xo.univ.t.G).left)).mpr
        (Set.mem_iInter.1 hy 0)
    obtain ⟨k, hk⟩ := exists_chart G.PP.isLB ((𝟙 _ ≫ h) y)
    have c1 : (𝟙 _ ≫ h) ≫ toGx m = 𝟙 _ := by rw [Category.id_comp, h0g]
    have e1 : gs (𝟙 _) y _ (s'.f (fun _ => j)) =
        (gw w (𝟙 _ ≫ h) y j k).val * (cst ((𝟙 _ ≫ h) ≫ G.G.hom) y a * gs (𝟙 _ ≫ h) y _ (τ.f k)) := by
      refine (congrArg (fun q => gs q y _ (s'.f (fun _ => j))) c1).symm.trans ?_
      refine (h₂ _ (𝟙 _ ≫ h) y j k mφ hk).trans (congrArg _ ?_)
      rw [ha k, gs_mul _ y _ hk, gs_constFn _ _ _ y hk]
    have e2 : gs (𝟙 _) y _ (s.f (fun _ => j)) = (gw w (𝟙 _ ≫ h) y j k).val * gs (𝟙 _ ≫ h) y _ (τ.f k) :=
      (congrArg (fun q => gs q y _ (s.f (fun _ => j))) c1).symm.trans (h₁ _ (𝟙 _ ≫ h) y j k mφ hk)
    have e3 : gs (𝟙 _) y _ (scal x a (fun _ => j)) = cst ((𝟙 _ ≫ h) ≫ G.G.hom) y a := by
      rw [show (𝟙 _ ≫ h) ≫ G.G.hom = 𝟙 _ ≫ (fst (Over.mk x) Xo.univ.t.G).left by rw [Category.assoc, hh]]
      exact gs_constFn (fst (Over.mk x) Xo.univ.t.G).left _ (𝟙 _) y hy a
    exact e1.trans ((mul_left_comm _ _ _).trans (Eq.symm ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) e3 e2))))
end GlobalTheory.Reg.ChartInhab
