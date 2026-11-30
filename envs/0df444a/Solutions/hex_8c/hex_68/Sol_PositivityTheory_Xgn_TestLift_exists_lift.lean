-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLift.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:12:08.706916+00:00
-- url     : https://prove2.me/submissions/edce11e8-9a1c-40bf-90f9-87c394b3f582

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Definitions.hex_06.hex_9f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLiftExists
import Theorems.hex_67.hex_ac.Thm_PositivityTheory_Xgn_TestLift_std_smul
import Theorems.hex_f9.hex_a0.Thm_PositivityTheory_Xgn_TestLift_exists_basis
import Theorems.hex_e4.hex_30.Thm_PositivityTheory_Xgn_TestLift_exists_pow_mem
import Theorems.hex_26.hex_11.Thm_PositivityTheory_Xgn_TestLift_mem_of_basis
import Theorems.hex_2b.hex_ca.Thm_PositivityTheory_Xgn_TestLift_onto_of_mod
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLift
open PositivityTheory.Xgn.A_graph_restrict_bc GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] {RC : Subalgebra o C}
  {v : Valuation C NNReal}
namespace PositivityTheory.Xgn.TestLift
theorem _root_.solution (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) {w : C} (hw : v w < 1) (hw0 : w ≠ 0) {r s n : ℕ}
    (hrs : r + s = n) {W : AddSubgroup (Fin r → C)} {om : AddSubgroup (Fin s → C)}
    (hW : LocFree RC r W) (hom : LocFree RC s om)
    (i : (Fin r → C) →ₗ[C] (Fin n → C)) (q : (Fin n → C) →ₗ[C] (Fin s → C))
    (h₁ : ∀ a, (w • a ∈ W ∧ 0 - i a ∈ stdLat RC (Fin n)) ↔ a ∈ W)
    (h₂ : ∀ c, (∃ b, w • b ∈ stdLat RC (Fin n) ∧ c - q b ∈ om) ↔ w • c ∈ om)
    (h₃ : ∀ b, (w • b ∈ stdLat RC (Fin n) ∧ 0 - q b ∈ om) ↔
      ∃ a, w • a ∈ W ∧ b - i a ∈ stdLat RC (Fin n)) :
    ∃ hb : (Fin r → C) →ₗ[C] (Fin n → C), Function.Injective hb ∧
      LinearMap.range hb = LinearMap.ker q ∧ (stdLat RC _).map q.toAddMonoidHom = om ∧
      (stdLat RC _).comap hb.toAddMonoidHom = W ∧
      (∀ a, w • a ∈ W → hb a - i a ∈ stdLat RC _) ∧
      ∀ a ∈ W, hb a - i a ∈ mulLat w (stdLat RC _) := by
  have hwR : w ∈ RC := (hv _).2 hw.le
  have hi : ∀ a ∈ W, i a ∈ stdLat RC (Fin n) := fun a ha => by
    simpa using ((h₁ a).2 ha).2
  have hq : ∀ b ∈ stdLat RC (Fin n), q b ∈ om := fun b hb => by
    simpa using ((h₃ b).2 ⟨0, by simp, by simpa using hb⟩).2
  have honto : ∀ z ∈ om, ∃ b ∈ stdLat RC (Fin n), q b = z := by
    refine onto_of_mod hv hw hom q fun z hz => ?_
    obtain ⟨b, hb, hc⟩ := (h₂ (w⁻¹ • z)).2 (by rwa [smul_inv_smul₀ hw0])
    refine ⟨_, hb, _, hc, ?_⟩
    rw [smul_sub, smul_inv_smul₀ hw0, map_smul]
    abel
  obtain ⟨e, he⟩ := exists_basis hv hW
  have heW : ∀ k, e k ∈ W := fun k => (he _).2 fun j => by
    rw [e.repr_self, Finsupp.single_apply]
    split_ifs
    · exact RC.one_mem
    · exact RC.zero_mem
  have hk : ∀ k, ∃ b ∈ stdLat RC (Fin n), q b = q (i (w⁻¹ • e k)) := fun k => by
    refine honto _ ?_
    simpa only [zero_sub, neg_mem_iff] using ((h₃ (i (w⁻¹ • e k))).2 ⟨w⁻¹ • e k,
      by rw [smul_inv_smul₀ hw0]; exact heW k, by simp⟩).2
  choose b hb hqb using hk
  let β : (Fin r → C) →ₗ[C] (Fin n → C) := e.constr C b
  have hβ : ∀ a ∈ W, β a ∈ stdLat RC (Fin n) := fun a ha =>
    mem_of_basis e β _ (fun _ hc _ hz => std_smul hc hz) (fun k => by simpa [β] using hb k) a
      ((he a).1 ha)
  have hcomp : q ∘ₗ (i - w • β) = 0 := e.ext fun k => by
    have : β (e k) = b k := by simp [β]
    simp [this, hqb, smul_inv_smul₀ hw0]
  have hd : ∀ a, (i - w • β) a - i a = -β (w • a) := fun a => by simp
  have hstep : ∀ a, (i - w • β) a ∈ stdLat RC (Fin n) → w • a ∈ W → a ∈ W := fun a ha hwa => by
    refine (h₁ a).1 ⟨hwa, ?_⟩
    have := (stdLat RC (Fin n)).sub_mem ((stdLat RC (Fin n)).neg_mem (hβ _ hwa)) ha
    rw [← hd] at this
    simpa only [zero_sub, sub_sub_cancel_left] using this
  have hcm : ∀ a, (i - w • β) a ∈ stdLat RC (Fin n) → a ∈ W := fun a ha => by
    obtain ⟨N, hN⟩ := exists_pow_mem hv hw (e.repr a)
    have h0 : w ^ N • a ∈ W := (he _).2 fun k => by simpa using hN k
    clear hN
    induction N with
    | zero => simpa using h0
    | succ N ih =>
      refine ih (hstep _ ?_ (by rwa [← mul_smul, ← pow_succ']))
      rw [map_smul]
      exact std_smul (RC.pow_mem hwR _) ha
  have hinj : Function.Injective (i - w • β) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    refine e.repr.injective (Finsupp.ext fun k => ?_)
    by_contra hne
    have hne' : e.repr a k ≠ 0 := by simpa using hne
    have h := (he _).1 (hcm ((w * e.repr a k)⁻¹ • a) (by rw [map_smul, ha, smul_zero]; exact zero_mem _)) k
    have h' : w⁻¹ ∈ RC := by
      convert h using 1
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      field_simp
    have := (hv _).1 h'
    rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 (by simpa using hw0))] at this
    exact absurd hw (not_lt.2 this)
  have hsurj : LinearMap.range q = ⊤ := by
    obtain ⟨g, hg⟩ := exists_basis hv hom
    rw [eq_top_iff, ← g.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, -, hx⟩ := honto (g k) ((hg _).2 fun j => by
      rw [g.repr_self, Finsupp.single_apply]
      split_ifs
      · exact RC.one_mem
      · exact RC.zero_mem)
    exact ⟨x, hx⟩
  refine ⟨i - w • β, hinj, ?_, ?_, ?_, fun a ha => ?_, fun a ha => ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.2 hcomp) ?_
    have h := q.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top] at h
    rw [LinearMap.finrank_range_of_inj hinj]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h ⊢
    omega
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hq x hx
    · intro z hz
      exact honto z hz
  · ext a
    refine ⟨hcm a, fun ha => ?_⟩
    change i a - w • β a ∈ stdLat RC (Fin n)
    exact AddSubgroup.sub_mem _ (hi a ha) (std_smul hwR (hβ a ha))
  · rw [hd]
    exact AddSubgroup.neg_mem _ (hβ _ ha)
  · exact ⟨-β a, AddSubgroup.neg_mem _ (hβ _ ha), by simp⟩
end PositivityTheory.Xgn.TestLift
