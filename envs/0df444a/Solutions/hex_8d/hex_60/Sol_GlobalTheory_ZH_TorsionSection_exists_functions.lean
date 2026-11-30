-- Prove2me | solution 1 for GlobalTheory.ZH.TorsionSection.exists_functions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:44:30.040941+00:00
-- url     : https://prove2.me/submissions/306e3843-7917-45b6-818c-af74a5ccf933

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermuteStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_b2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionExtendingTorsionPointsSupport
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_90.hex_99.Thm_GlobalTheory_ZH_OpenPart_isOpen_supI_subset
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_58.hex_e3.Thm_GlobalTheory_ZH_valR_of_field
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsionSection
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.TorsionSection
theorem _root_.solution (hB : BaseFacts S M U₀ EE) (Q : Clos ρ M U₀ EE) (z' : M.Z) {a : S.Gam}
    (ha : a ∈ S.HH M z') :
    ∃ (W : M.Z.Opens) (l : Q.Λ) (_ : W ≤ Q.W l) (t : Ω) (i : S.J) (f : S.J → Γ(M.Z, W)), z' ∈ W ∧ t ≠ 0 ∧
      (∀ w ∈ W, S.supI M z' ⊆ S.supI M w) ∧ (∀ k, valF M.pt W (f k) = (Q.B l k ⬝ᵥ S.ev a) / t) ∧
      ∀ (K : Type) [Field K] (y : Sp K ⟶ M.Z) (ψ : o →+* K), ⊤ ≤ y ⁻¹ᵁ W → y ≫ M.s = spMap ψ →
        ∑ j, ψ (S.proj (S.TT M z') 0 j i) *
          ((Q.c l).map (valR y (Q.W l))).mulVec (fun k => valR y W (f k)) j ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hB.ov.div z'
  obtain ⟨h1, i, h2, h3⟩ := hB.sec z' x₀ hx₀ a ha
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 (Q.cover.ge (Set.mem_univ z'))
  set d := (fun j => algebraMap o Ω (S.proj (S.TT M z') 0 j i)) ⬝ᵥ S.ev a with hd
  let V : M.Z.Opens := ⟨(⋂ k, {w | (Q.B l k ⬝ᵥ S.ev a) / S.th x₀ ∈ M.O w}) ∩ {w | S.th x₀ / d ∈ M.O w} ∩
      {w | S.supI M z' ⊆ S.supI M w},
    ((isOpen_iInter_of_finite fun _ => M.isOpen_setOf_mem_O _).inter (M.isOpen_setOf_mem_O _)).inter
      (OpenPart.isOpen_supI_subset z')⟩
  have hz : z' ∈ V ⊓ Q.W l := ⟨⟨⟨Set.mem_iInter.2 fun k => h1 _ (by
    rw [Q.basis l z' hl]; exact Submodule.subset_span ⟨k, rfl⟩), h3⟩, fun _ h => h⟩, hl⟩
  have hne : ((V ⊓ Q.W l : M.Z.Opens) : Set M.Z).Nonempty := ⟨z', hz⟩
  choose f hf using fun k => (RatModel.mem_ringOn_iff_exists hne (x := (Q.B l k ⬝ᵥ S.ev a) / S.th x₀)).1
    (RatModel.mem_ringOn.2 fun w hw => Set.mem_iInter.1 hw.1.1.1 k)
  obtain ⟨u, hu⟩ := (RatModel.mem_ringOn_iff_exists hne (x := S.th x₀ / d)).1
    (RatModel.mem_ringOn.2 fun w hw => hw.1.1.2)
  refine ⟨V ⊓ Q.W l, l, inf_le_right, S.th x₀, i, f, hz, hx₀.1, fun w hw => hw.1.2, hf, ?_⟩
  have key : ∀ (K : Type) [Field K] (y : Sp K ⟶ M.Z) (ψ : o →+* K) (hy : ⊤ ≤ y ⁻¹ᵁ (V ⊓ Q.W l)),
      y ≫ M.s = spMap ψ → CrdCalc.valHom y _ hy (∑ j, constFn M.s _ (S.proj (S.TT M z') 0 j i) *
        ∑ k, resG M.Z inf_le_right (Q.c l j k) * f k) = ∑ j, ψ (S.proj (S.TT M z') 0 j i) *
          ((Q.c l).map (valR y (Q.W l))).mulVec (fun k => valR y _ (f k)) j := by
    intro K _ y ψ hy hψ
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_sum, ← CrdCalc.valR_eq, GlobalTheory.Points.valR_constFn_of_over M.s ψ y hψ _ hy]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_mul, ← CrdCalc.valR_eq, ← CrdCalc.valR_eq, CrdCalc.valR_res y _ hy]
    rfl
  have hone : u * (∑ j, constFn M.s _ (S.proj (S.TT M z') 0 j i) *
      ∑ k, resG M.Z inf_le_right (Q.c l j k) * f k) = 1 := by
    have hp := M.top_le_preimage_pt hne
    refine M.res_injective _ hne ?_
    rw [map_one, map_mul, M.res_apply, hu]
    have e := key Ω M.pt _ hp M.pt_s
    have e2 : (fun k => valR M.pt _ (f k)) = (S.th x₀)⁻¹ • (Q.B l).mulVec (S.ev a) := by
      funext k
      exact (hf k).trans (by rw [div_eq_inv_mul]; rfl)
    have e3 : (Q.c l).map (valR M.pt (Q.W l)) * Q.B l = 1 := Q.c_inv l
    rw [e2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, e3, Matrix.one_mulVec] at e
    have e4 : ∑ j, algebraMap o Ω (S.proj (S.TT M z') 0 j i) * ((S.th x₀)⁻¹ • S.ev a) j = (S.th x₀)⁻¹ * d := by
      rw [hd, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rw [M.res_apply, ← valR_of_field, CrdCalc.valR_eq _ _ hp, e, e4]
    have := hx₀.1
    field_simp
  intro K _ y ψ hy hψ
  rw [← key K y ψ hy hψ]
  have := congrArg (CrdCalc.valHom y _ hy) hone
  rw [map_mul, map_one] at this
  exact right_ne_zero_of_mul_eq_one this
end GlobalTheory.ZH.TorsionSection
