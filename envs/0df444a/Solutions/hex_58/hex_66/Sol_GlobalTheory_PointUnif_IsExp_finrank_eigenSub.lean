-- Prove2me | solution 1 for GlobalTheory.PointUnif.IsExp.finrank_eigenSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:55.717192+00:00
-- url     : https://prove2.me/submissions/67a4b0ca-25bd-43a6-926d-b8a9fb349093

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a0.hex_f8.Thm_GlobalTheory_LieEtale_lieMult_iff
import Theorems.hex_62.hex_ea.Thm_GlobalTheory_PointUnif_deriv_comp
import Theorems.hex_30.hex_e1.Thm_GlobalTheory_PointUnif_deriv_linear
import Theorems.hex_c2.hex_12.Thm_GlobalTheory_PointUnif_deriv_mul
import Theorems.hex_fd.hex_6e.Thm_GlobalTheory_PointUnif_deriv_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointUnif
open GlobalTheory.TangentOrigin GlobalTheory.LieEtale GlobalTheory.EigenSplit
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp ℂ ⟶ S} {g g' : ℕ}
variable {e : (Fin g → ℂ) → (Over.mk y ⟶ G)}
variable {O : Type} [CommRing O] (act : OAct O G)
namespace GlobalTheory.PointUnif
namespace IsExp
theorem _root_.solution (he : IsExp e) (ρ : O →+* Module.End ℂ (Fin g → ℂ))
    (hρ : ∀ a z, e (ρ a z) = e z ≫ act.act a) {τ : O →+* ℂ} {n : ℕ} (hn : LieMult act y τ n) :
    Module.finrank ℂ (eigenSub ρ τ) = n := by
  choose d hd hu using he.2.2.2.1
  have h0 : (e 0).left = (1 : Over.mk y ⟶ G).left := by rw [he.zero]
  have hinj : Function.Injective d := fun w w' h =>
    (he.2.2.2.2 (d w) (hd w).1).unique (hd w) (h ▸ hd w')
  have hadd : ∀ w w', d (w + w') = d w * d w' := fun w w' => (hu _ _ (deriv_mul h0 (hd w) (hd w'))).symm
  have hsm : ∀ c w, epsPtScale y c ≫ d w = d (c • w) := fun c w => hu _ _ (deriv_smul (hd w) c)
  have hact : ∀ a w, d w ≫ act.act a = d (ρ a w) := fun a w => hu _ _ (by
    refine (deriv_linear he.2.2.1 (ρ a)).1 ?_
    simp only [hρ]
    exact deriv_comp (hd w) (act.act a).left)
  have hz : d 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  have hsum : ∀ (m : ℕ) (w : Fin m → Fin g → ℂ), (List.ofFn fun i => d (w i)).prod = d (∑ i, w i) := by
    intro m
    induction m with
    | zero => intro w; simp [hz]
    | succ m ih => intro w; rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ, hadd]
  have heig : ∀ w, Eig (epsPtZero y) (epsPtScale y) act.act τ (d w) ↔ w ∈ eigenSub ρ τ := fun w => by
    rw [mem_eigenSub, Eig, and_iff_right (Over.OverMorphism.ext ((hd w).1.trans h0))]
    simp only [hact, hsm, hinj.eq_iff]
  obtain ⟨v, hv, h⟩ := (lieMult_iff y act τ n).1 hn
  have : ∀ i, ∃ w, v i = d w := fun i => by
    obtain ⟨w, hw, -⟩ := he.2.2.2.2 (v i) ((congrArg (·.left) (hv i).1).trans h0.symm)
    exact ⟨w, hu _ _ hw⟩
  choose w hw using this
  obtain rfl : v = fun i => d (w i) := funext hw
  let L : (Fin n → ℂ) →ₗ[ℂ] eigenSub ρ τ := Fintype.linearCombination ℂ fun i => ⟨w i, (heig _).1 (hv i)⟩
  have hL : Function.Bijective L := (Function.bijective_iff_existsUnique _).2 fun x => by
    refine (existsUnique_congr fun c => ?_).1 (h _ ((heig x.1).2 x.2))
    simp only [hsm, hsum, hinj.eq_iff]
    rw [eq_comm, Subtype.ext_iff]
    simp [L, Fintype.linearCombination_apply]
  rw [← (LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_fin_fun]
end IsExp
end GlobalTheory.PointUnif
