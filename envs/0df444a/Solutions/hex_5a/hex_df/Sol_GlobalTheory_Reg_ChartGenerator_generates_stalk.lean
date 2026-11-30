-- Prove2me | solution 1 for GlobalTheory.Reg.ChartGenerator.generates_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:05:52.188044+00:00
-- url     : https://prove2.me/submissions/d7bbe601-de18-4a2c-b1c8-4d8940f65685

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_55.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFibreSectionNowhereZeroOfPullbackTriple
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibre
import Theorems.hex_58.hex_31.Thm_GlobalTheory_Reg_ChartGenerator_flat_fromSpecStalk
import Theorems.hex_d3.hex_12.Thm_GlobalTheory_Reg_ChartGenerator_stalkMap_injective
import Theorems.hex_36.hex_bb.Thm_GlobalTheory_Reg_ChartGenerator_fromSpecStalk_mem
import Theorems.hex_6f.hex_d5.Thm_GlobalTheory_Reg_ChartGenerator_gs_fromSpecStalk
import Theorems.hex_29.hex_85.Thm_GlobalTheory_Reg_ChartGenerator_generates_of_isLocalRing
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_11.hex_35.Thm_GlobalTheory_SectionBaseChange_fibre_nonzero_of_pull
import Theorems.hex_9d.hex_24.Thm_GlobalTheory_SectionBaseChange_gs_comp_stalkMap
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_8a.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_iso_linComb
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartGenerator
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.SectionBaseChange GlobalTheory.SecTransport GlobalTheory.Frames
namespace GlobalTheory.Reg.ChartGenerator
theorem _root_.solution (hT : SecTwistSt) {S : Scheme.{0}} (P : PolAV S) {B : Scheme.{0}}
    {t : B ⟶ S} {X' : Scheme.{0}} {q : X' ⟶ B} {φ : X' ⟶ P.A.left} (hφ : IsPullback φ q P.A.hom t) {L' : LB X'}
    (hL' : L'.IsLB) (hw : LBIso L' (P.L.pull φ)) (θ : L'.Sec) (hθ : ∀ y : B, ∃ x : X', q x = y ∧ x ∈ nonzeroLocus θ)
    (s : L'.Sec) (p : B) :
    (∃ (U : B.Opens) (a : Γ(B, U)), p ∈ U ∧ ∀ k, ∀ x ∈ L'.U k, q x = p →
      gs (𝟙 X') x _ (s.f k) = gs q x U a * gs (𝟙 X') x _ (θ.f k)) ∧
    ∀ (U : B.Opens) (a a' : Γ(B, U)), p ∈ U →
      (∀ k, ∀ x ∈ L'.U k, q x ∈ U → gs (𝟙 X') x _ (s.f k) = gs q x U a * gs (𝟙 X') x _ (θ.f k)) →
      (∀ k, ∀ x ∈ L'.U k, q x ∈ U → gs (𝟙 X') x _ (s.f k) = gs q x U a' * gs (𝟙 X') x _ (θ.f k)) →
      gs (𝟙 B) p U a = gs (𝟙 B) p U a' := by
  let u : Sp (B.presheaf.stalk p) ⟶ B := B.fromSpecStalk p
  have hι : Flat u := flat_fromSpecStalk p
  let T : Over S := Over.mk (u ≫ t)
  have big : IsPullback (snd T P.A).left (fst T P.A).left P.A.hom (u ≫ t) := (IsPullback.of_hasPullback _ _).flip
  let ρ : (T ⊗ P.A).left ⟶ X' := hφ.lift (snd T P.A).left ((fst T P.A).left ≫ u) (by rw [Category.assoc]; exact big.w)
  have ρ₁ : ρ ≫ φ = (snd T P.A).left := hφ.lift_fst _ _ _
  have ρ₂ : ρ ≫ q = (fst T P.A).left ≫ u := hφ.lift_snd _ _ _
  have sq : IsPullback ρ (fst T P.A).left q u := IsPullback.of_right (by rw [ρ₁]; exact big) ρ₂ hφ
  have hρ : Flat ρ := MorphismProperty.of_isPullback (P := @Flat) sq.flip hι
  have := P.isAb.comm
  have e : translPt P.A (1 : T ⟶ P.A) = snd T P.A := by
    show (fst T P.A ≫ 1) * snd T P.A = _
    rw [MonObj.comp_one, _root_.one_mul]
  have h₁ : LBIso (twistLB P.A P.L 1 (1 : T ⟶ P.A)) (P.L.pull (snd T P.A).left) :=
    exists_iso_linComb (F := (snd T P.A).left) P.isLB (K := Fin 2)
      ![(snd T P.A).left, (translPt P.A (1 : T ⟶ P.A)).left] ![((1 : ℕ) : ℤ) - 1, 1] (fun U _ k => by
        rw [e]; simp [Fin.prod_univ_succ])
  have hM : (twistLB P.A P.L 1 (1 : T ⟶ P.A)).IsLB := DVR.linComb_isLB P.L P.isLB _ _
  have m : ∀ (j : PUnit → P.L.ι) (y : (T ⊗ P.A).left), y ∈ (P.L.pull (snd T P.A).left).U j →
      ρ y ∈ (P.L.pull φ).U j := fun j y h =>
    mem_pull.2 ((congrArg (fun e => e y ∈ P.L.U (j PUnit.unit)) ρ₁).mpr (mem_pull.1 h))
  let cp : ChartPull (P.L.pull (snd T P.A).left) (P.L.pull φ) ρ :=
    { idx := fun j => j
      le := m
      g := fun y i j hi hj => (gm_pull_g P.L _ (𝟙 _) y i j hi hj).trans
        (Eq.trans (by rw [ρ₁, Category.id_comp]) (gm_pull_g P.L φ ρ y _ _ (m i y hi) (m j y hj)).symm) }
  obtain ⟨w, hw'⟩ := LBIso.trans hM (DVR.linComb_isLB P.L P.isLB _ _) (DVR.linComb_isLB L' hL' _ _) h₁
    (LBIso.chartPull cp (chartPullPull L' ρ ρ rfl) hw.symm)
  have down := sec_pull_down ((isGen_iff w).1 hw') hL' hM
  obtain ⟨θU, hθU⟩ := down θ
  obtain ⟨sU, hsU⟩ := down s
  have G := generates_of_isLocalRing hT P _ (u ≫ t) θU (fibre_nonzero_of_pull hM hθU sq hθ _) sU
  have key : ∀ (U : B.Opens) (a : Γ(B, U)) (y : (T ⊗ P.A).left) k j, p ∈ U → ρ y ∈ L'.U k →
      y ∈ (twistLB P.A P.L 1 (1 : T ⟶ P.A)).U j →
      (gs (𝟙 _) y _ (sU.f j) = cst (fst T P.A).left y (gs (𝟙 B) p U a) * gs (𝟙 _) y _ (θU.f j) ↔
      gs (𝟙 X') (ρ y) _ (s.f k) = gs q (ρ y) U a * gs (𝟙 X') (ρ y) _ (θ.f k)) := fun U a y k j hp hk hj => by
    have hq : q (ρ y) ∈ U := (congrArg (fun e => e y ∈ U) ρ₂).mpr (fromSpecStalk_mem p hp _)
    have inj := stalkMap_injective ρ y
    have c : (ρ.stalkMap y).hom (gs q (ρ y) U a) = cst (fst T P.A).left y (gs (𝟙 B) p U a) := by
      rw [gs_comp_stalkMap ρ q y U hq, ρ₂]
      exact gs_fromSpecStalk p hp _ y a
    have e₁ := hsU _ (𝟙 _) y k j hk hj
    have e₂ := hθU _ (𝟙 _) y k j hk hj
    rw [Category.id_comp] at e₁ e₂
    rw [← inj.eq_iff, map_mul, c, ← gs_stalkMap ρ y _ hk, ← gs_stalkMap ρ y _ hk, e₁, e₂, mul_left_comm,
      Units.mul_right_inj]
  refine ⟨?_, fun U a a' hp h h' => G.unique (fun j y hj => ?_) (fun j y hj => ?_)⟩
  · obtain ⟨a₀, ha₀, -⟩ := G
    obtain ⟨U, hU, a, rfl⟩ := B.presheaf.exists_germ_eq a₀
    refine ⟨U, a, hU, fun k x hk hx => ?_⟩
    obtain ⟨y, h₁, -⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint _)
      (hx.trans Scheme.fromSpecStalk_closedPoint.symm)
    obtain rfl : ρ y = x := h₁
    obtain ⟨j, hj⟩ := exists_chart hM y
    refine (key U a y k j hU hk hj).1 ?_
    rw [gs_eq (𝟙 B) p U hU]
    exact ha₀ j y hj
  · obtain ⟨k, hk⟩ := exists_chart hL' (ρ y)
    exact (key U a y k j hp hk hj).2 (h k _ hk ((congrArg (fun e => e y ∈ U) ρ₂).mpr (fromSpecStalk_mem p hp _)))
  · obtain ⟨k, hk⟩ := exists_chart hL' (ρ y)
    exact (key U a' y k j hp hk hj).2 (h' k _ hk ((congrArg (fun e => e y ∈ U) ρ₂).mpr (fromSpecStalk_mem p hp _)))
end GlobalTheory.Reg.ChartGenerator
