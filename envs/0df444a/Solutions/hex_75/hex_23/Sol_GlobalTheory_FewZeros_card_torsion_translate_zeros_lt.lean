-- Prove2me | solution 1 for GlobalTheory.FewZeros.card_torsion_translate_zeros_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:58:07.400153+00:00
-- url     : https://prove2.me/submissions/03a2b343-d9f4-44ba-9dc4-292a0aa44d80

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Theorems.hex_cb.hex_8c.Thm_GlobalTheory_FewZeros_card_lt_of_quotient
import Theorems.hex_34.hex_96.Thm_GlobalTheory_FewZeros_exists_sec_prod
import Theorems.hex_94.hex_4a.Thm_GlobalTheory_FewZeros_exists_sec_of_formEq_id
import Theorems.hex_be.hex_0c.Thm_GlobalTheory_FewZeros_card_lt_fibre
import Theorems.hex_d4.hex_90.Thm_GlobalTheory_FewZeros_dim_le
import Theorems.hex_67.hex_64.Thm_GlobalTheory_FewZeros_exists_weight_zero
import Theorems.hex_a1.hex_d8.Thm_GlobalTheory_FewZeros_exists_points_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1e.hex_c3.Thm_GlobalTheory_ThetaUnit_exists_thick_pt
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros
namespace GlobalTheory.FewZeros
theorem _root_.solution :
    Out.Laws → Out.Laws2 → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V], IsAdicComplete (IsLocalRing.maximalIdeal V) V → ∀ (D : Out.DegData V (IsLocalRing.maximalIdeal V)) (A : Out.PolAV (Sp (FractionRing V))) (G : Over (Sp V)) [GrpObj G] [IsCommMonObj G] (U : Out.Unif (IsLocalRing.maximalIdeal V) D A G) (L : LB G.left) (θ : LB.Sec L), L.IsLB → LBIso L U.LG.L → (∃ x ∈ Out.nonzeroLocus θ, G.hom x = IsLocalRing.closedPoint V) → ∀ (K : Type) [Field K] [IsAlgClosed K] (r : Sp K ⟶ Sp V) (N n : ℕ), Set.range r = {IsLocalRing.closedPoint V} → 4 ≤ N → (n : K) ≠ 0 → 6 * (N ^ A.g * A.g.factorial) < n ^ 2 → ∀ c : Over.mk r ⟶ G, 6 * Nat.card {h : Over.mk r ⟶ G // h ^ n = 1 ∧ ¬ ⊤ ≤ (c * h).left ⁻¹ᵁ Out.nonzeroLocus θ} < Nat.card {h : Over.mk r ⟶ G // h ^ n = 1} := by
  intro h h₂ V _ _ _ _ D A G _ _ U L θ hL hiso hθ K _ _ r N n hr hN hn hb c
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun e => hn (by rw [e, Nat.cast_zero])
  obtain ⟨θ', hθ'⟩ := exists_sec_nonzeroLocus_eq_of_lbIso U.LG.isLB hL hiso.symm θ
  obtain ⟨σ, hσ⟩ : ∃ σ : Out.H0 U.LG.L 1, ∀ y, y ∈ Out.nonzeroLocus σ ↔
      ∀ _ : PUnit, (𝟙 G.left : G.left ⟶ G.left) y ∈ Out.nonzeroLocus θ' :=
    exists_sec_prod U.LG.isLB θ' (fun _ : PUnit => 𝟙 G.left) fun _ _ _ => by simp
  obtain ⟨f, hf⟩ := exists_weight_zero h.globalFns U σ
  obtain ⟨s, hs⟩ := exists_sec_of_formEq_id D.toPre.P.isLB (fun U _ k => by
    have e : toUnit D.toPre.P.A ≫ D.toPre.c 0 = 1 := cPoint_zero (D := D.toPre) _
    have e₁ : padd D.toPre.P.A (𝟙 D.toPre.P.A) 1 = 𝟙 D.toPre.P.A := _root_.mul_one (𝟙 D.toPre.P.A)
    have e₂ : toUnit D.toPre.P.A ≫ η[D.toPre.P.A] = 1 := rfl
    simp [Out.DegPre.famφB, Out.DegPre.famε, Fin.prod_univ_four, e, e₁, e₂]) f
  have key : ∀ y, DVR.fGl (IsLocalRing.maximalIdeal V) G 0 y ∈ Out.nonzeroLocus θ ↔
      DVR.pGl U.toUnifPre 0 y ∈ Out.nonzeroLocus s := fun y => by
    rw [hs, ← hf, hσ, ← hθ']
    exact ⟨fun h _ => h, fun h => h ⟨⟩⟩
  obtain ⟨p, hp, hk, hfin, hy⟩ := exists_points_hom U.toUnifPre r hr hn1
  have H := card_lt_fibre h h₂ D.toPre.P r s (by
    obtain ⟨x, hx, hx'⟩ := hθ
    obtain ⟨y, rfl⟩ := ThetaUnit.exists_thick_pt le_rfl 0 G x hx'
    have hc : DVR.pGl U.toUnifPre 0 ≫ D.toPre.P.A.hom = DVR.fGl (IsLocalRing.maximalIdeal V) G 0 ≫ G.hom :=
      (Over.w (U.gt 0).pG).trans (Over.w (Out.fstG _ 0 G)).symm
    refine ⟨_, (key y).1 hx, ?_⟩
    rw [hr]
    exact (congrArg (fun q => q y) hc).trans hx') (dim_le U.toUnifPre) hN hn hb (p c)
  refine card_lt_of_quotient p n 6 hp hk (hfin (Nat.finite_of_card_ne_zero (by omega))) _
    (fun b => ¬ ⊤ ≤ (p c * b).left ⁻¹ᵁ Out.nonzeroLocus s) (fun x hx hh => hx fun z _ => ?_) H
  obtain ⟨y, h₁, h₂⟩ := hy (c * x)
  rw [← map_mul, ← h₂] at hh
  rw [← h₁]
  exact (key (y z)).2 (hh (Set.mem_univ z))
end GlobalTheory.FewZeros
