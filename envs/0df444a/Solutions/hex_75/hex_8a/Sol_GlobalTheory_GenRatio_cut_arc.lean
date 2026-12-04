-- Prove2me | solution 1 for GlobalTheory.GenRatio.cut_arc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:18.238905+00:00
-- url     : https://prove2.me/submissions/de9be1e2-b8ee-499c-9eff-c1b68d25d60c

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_ac.hex_e3.Thm_GlobalTheory_GenRatio_gs_of_isoMaps
import Theorems.hex_5e.hex_e0.Thm_GlobalTheory_GenRatio_rigIso_eq
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_Reg_ChartInhab_exists_inv
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_Reg_ChartInhab_le_toGx
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_Reg_ChartInhab_toGx_fst
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_Reg_ChartInhab_toGx_snd
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_Reg_LiftUnique_cube_rig_comp
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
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
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}
namespace GlobalTheory.GenRatio
theorem _root_.solution (hG : Out.GlobalFnsSt) (h₀ : RigIso Y.m0.toSABMap w₀) (h₁ : RigIso Y.m w₁)
    {A S : Type} [CommRing A] [CommRing S] (io : A →+* S) {χ : Sp A ⟶ Y.X} {t : SAB H (Sp A)} (m : SABMap t Y.t χ)
    (θ : LB.Sec t.PP.L) (r : A) (w : LB.Iso t.PP.L (Y.t.PP.L.pull m.φ)) (hw : RigIso m w)
    (hθ : ∀ (Z : Scheme.{0}) (q : Z ⟶ t.G.left) (p : Z) j k,
      m.φ (q p) ∈ Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j → q p ∈ t.PP.L.U k →
      gs (q ≫ m.φ) p _ (s₀ j) = (gw w q p j k).val * (Geo.Tor.cst (q ≫ t.G.hom) p r * gs q p _ (θ.f k)))
    {z : Sp S ⟶ Xo.XF c} {x : Sp S ⟶ Xo.X} (s : LB.Sec (PPx x)) {t' : SAB H (Sp S)} (m1 : SABMap t' Xo.univ.t x)
    (m2 : SABMap t' t (spMap io)) (φ : t'.G.left ⟶ Y.oF.t.G.left) (zj : z ≫ Y.j = spMap io ≫ χ)
    (zx : z ≫ pullback.fst _ _ = x) (φb : φ ≫ Y.oF.t.G.hom = t'.G.hom ≫ z) (φ1 : φ ≫ Y.m0.toSABMap.φ = m1.φ)
    (φ2 : φ ≫ Y.m.φ = m2.φ ≫ m.φ) (w1 : LB.Iso t'.PP.L (Xo.univ.t.PP.L.pull m1.φ))
    (w2 : LB.Iso t'.PP.L (t.PP.L.pull m2.φ)) (σ' : LB.Sec t'.PP.L) (s1 : LB.Sec (Xo.univ.t.PP.L.pull m1.φ))
    (θ2 : LB.Sec (t.PP.L.pull m2.φ)) (r1 : RigIso m1 w1) (r2 : RigIso m2 w2) (i1 : IsoMaps w1 σ' s1)
    (i2 : IsoMaps w2 σ' θ2) (ps : PullSec m2.φ θ θ2)
    (hc : ∀ g : t'.G.left ⟶ Gx x, g ≫ (snd (Over.mk x) Xo.univ.t.G).left = m1.φ →
        g ≫ (fst (Over.mk x) Xo.univ.t.G).left = t'.G.hom →
        ∀ j (h : (Xo.univ.t.PP.L.pull m1.φ).U j ≤ g ⁻¹ᵁ (PPx x).U (fun _ => j PUnit.unit)),
          s1.f j = (g.appLE _ _ h).hom (s.f (fun _ => j PUnit.unit))) :
    Cut Y V s₀ w₀ w₁ z x (io r) s := by
  subst zx
  obtain ⟨n, en⟩ := sabCancel pullCubCancel E H _ _ _ Xo.univ.t Y.oF.t t' _ z Y.m0.toSABMap m1
  have en' : m1.φ = n.φ ≫ Y.m0.toSABMap.φ := en
  obtain rfl : φ = n.φ := by
    apply Y.m0.toSABMap.cart.1.hom_ext
    · exact φ1.trans en'
    · rw [φb, n.cart.1.w]
  obtain ⟨wn, rn⟩ := exists_rigIso n
  obtain ⟨w1', r1', T1⟩ := cube_rig_comp Y.m0.toSABMap.cm n.cm m1.cm en'
    (by rw [m1.base, n.base, Y.m0.toSABMap.base]) _ _ _ w₀ wn h₀ rn
  obtain rfl : w1' = w1 := rigIso_eq hG m1 m1 r1' r1
  obtain ⟨N, eN, wN, rN, TN⟩ := exists_comp_rig m m2 _ zj hw r2
  obtain ⟨wN', rN', TN'⟩ := cube_rig_comp Y.m.cm n.cm N.cm (eN.trans φ2.symm)
    (by rw [N.base, n.base, Y.m.base]; rfl) _ _ _ w₁ wn h₁ rn
  obtain rfl : wN' = wN := rigIso_eq hG N m1 rN' rN
  obtain ⟨h, hφ, hh, -, h0g⟩ := exists_inv m1
  intro Z g f p j k j₀ a₁ a₂ b₁ b₂ b₃
  have ef : (g ≫ h) ≫ n.φ = f := by
    apply Y.m0.toSABMap.cart.1.hom_ext
    · refine Eq.trans ?_ a₁.symm
      rw [Category.assoc, Category.assoc, ← hφ, en']
    · rw [a₂, Category.assoc, n.cart.1.w, Category.assoc, reassoc_of% hh]
  subst ef
  obtain ⟨k', hk'⟩ := exists_chart t'.PP.isLB ((g ≫ h) p)
  obtain ⟨i, hi⟩ := exists_chart t.PP.isLB (m2.φ ((g ≫ h) p))
  have c₁ : m1.φ ((g ≫ h) p) ∈ Xo.univ.t.PP.L.U j₀ :=
    (congrArg (fun q => q ((g ≫ h) p) ∈ Xo.univ.t.PP.L.U j₀) en').mpr b₃
  have c₂ : m.φ (m2.φ ((g ≫ h) p)) ∈ Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j :=
    (congrArg (fun q => q ((g ≫ h) p) ∈ Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j) φ2).mp b₁
  have c₃ : N.φ ((g ≫ h) p) ∈ Y.t.PP.L.U j :=
    (congrArg (fun q => q ((g ≫ h) p) ∈ Y.t.PP.L.U j) eN).mpr c₂.2
  have le₁ : (Xo.univ.t.PP.L.pull m1.φ).U (fun _ => j₀) ≤ toGx m1 ⁻¹ᵁ (PPx _).U (fun _ => j₀) :=
    fun q hq => le_toGx m1 j₀ (mem_pull.1 hq)
  have le₂ : (t.PP.L.pull m2.φ).U (fun _ => i) ≤ m2.φ ⁻¹ᵁ t.PP.L.U i := fun q hq => mem_pull.1 hq
  have u₁ := gs_of_isoMaps i1 Z (g ≫ h) p j₀ k' c₁ hk'
  have u₂ := gs_of_isoMaps i2 Z (g ≫ h) p i k' hi hk'
  rw [hc (toGx m1) (toGx_snd m1) (toGx_fst m1) (fun _ => j₀) le₁,
    gs_appLE (toGx m1) _ _ le₁ (g ≫ h) p (mem_pull.2 c₁), Category.assoc, h0g, Category.comp_id,
    T1 Z _ p j₀ k k' c₁ b₂ hk'] at u₁
  rw [ps (fun _ => i) le₂, gs_appLE m2.φ _ _ le₂ (g ≫ h) p (mem_pull.2 hi)] at u₂
  have u₃ := hθ Z ((g ≫ h) ≫ m2.φ) p j i c₂ hi
  have u₄ := congrArg Units.val ((TN Z (g ≫ h) p j i k' c₂.2 hi hk').symm.trans (TN' Z (g ≫ h) p j k k' c₃ b₂ hk'))
  have eg : ((g ≫ h) ≫ n.φ) ≫ Y.m.φ = ((g ≫ h) ≫ m2.φ) ≫ m.φ := by rw [Category.assoc, φ2, Category.assoc _ m2.φ]
  have ec : ((g ≫ h) ≫ m2.φ) ≫ t.G.hom = (g ≫ (fst (Over.mk (z ≫ pullback.fst _ _)) Xo.univ.t.G).left) ≫ spMap io := by
    rw [Category.assoc, m2.cart.1.w, Category.assoc, reassoc_of% hh, Category.assoc]
  rw [ec, cst_comp, u₂] at u₃
  rw [Units.val_mul, Units.val_mul] at u₄
  rw [eg, u₃, u₁, Units.val_mul]
  linear_combination ((gw w₀ ((g ≫ h) ≫ n.φ) p j₀ k).val * Geo.Tor.cst (g ≫ (fst (Over.mk (z ≫ pullback.fst _ _)) Xo.univ.t.G).left) p (io r) * gs (g ≫ h) p _ (σ'.f k')) * u₄
end GlobalTheory.GenRatio
