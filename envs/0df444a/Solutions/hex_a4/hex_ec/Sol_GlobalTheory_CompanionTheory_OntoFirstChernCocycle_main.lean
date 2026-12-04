-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:06:43.218152+00:00
-- url     : https://prove2.me/submissions/954960ff-ec85-49b3-93d9-20691130f826

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
import Theorems.hex_90.hex_33.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_lift_unit
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_lf_fac
import Theorems.hex_d0.hex_c3.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_hab1
import Theorems.hex_5d.hex_c1.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_J_le
import Theorems.hex_7a.hex_b6.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_W_mem
import Theorems.hex_e8.hex_61.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_twisted_log_cocycle_d
import Theorems.hex_bb.hex_7f.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tw_id
import Theorems.hex_70.hex_28.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_form_one
import Theorems.hex_8a.hex_c8.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_exists_lift
import Theorems.hex_8e.hex_7a.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_cls_congr
import Theorems.hex_3e.hex_7c.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_he_A
import Theorems.hex_87.hex_56.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_hn_A
import Theorems.hex_5d.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tau_ev__81b501a694ec
import Theorems.hex_a1.hex_d3.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_mk3
import Theorems.hex_16.hex_91.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_mk2
import Theorems.hex_d9.hex_e3.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tau_alg
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_05.hex_79.Thm_CrystallineSemistableComparison_Auxff_cls_congr
import Theorems.hex_30.hex_61.Thm_GlobalTheory_CompanionTheory_EtNil_exists_lift
import Theorems.hex_3b.hex_41.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_cls_eq_d
import Theorems.hex_3e.hex_5d.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_form_rep
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_26.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution : CrystallineSemistableComparison.Onto.FirstChernCoboundary := by
  intro K _ Y q D ι U σ hσ r hr hc
  have hsec : ∀ c : (PU q U).FullSubcategory, ∃ V ∈ 𝒱D D, InU V ((PU q U).ι.obj c) := by
    rintro ⟨T, α, h⟩
    exact ⟨U α, ⟨σ α, hσ α⟩, h⟩
  obtain ⟨Λ⟩ : Nonempty (CLiftK (PU q U).ι D) := by
    refine exists_lift _ D ?_
    rintro ⟨T, α, h⟩
    exact ⟨lf T h ≫ σ α, by rw [Category.assoc, hσ, lf_fac]; rfl⟩
  obtain ⟨f, hf, hcl, hval⟩ := hc (PU q U).FullSubcategory (PU q U).ι hsec Λ
  have hy : CH.d ((PU q U).ι ⋙ G q 1) 2 ((CH.Mor.restrict (G q 1) (PU q U).ι).pullC 2 r) = 0 := by
    rw [CH.Mor.d_pullC, hr, map_zero]
  obtain ⟨bb, hbb⟩ := cls_eq_d (F := (PU q U).ι ⋙ G q 1) hy hf hcl
  have ex : ∀ (α : ι) (c : (inU q (U α)).FullSubcategory), ∃ t : ((HH (inU q (U α)).ι).obj c)ˣ,
      Ideal.Quotient.mk c.obj.J (show c.obj.B from (t : (HH (inU q (U α)).ι).obj c)) =
        gam ((inU q (U α)).ι.obj c) (Units.val (D.u _ _ (he_A Λ σ hσ α c))) := fun α c => lift_unit c.obj _
  choose t ht using ex
  have hW : ∀ (α : ι) {c c' : (inU q (U α)).FullSubcategory} (φ : c ⟶ c'),
      ((tw (fun φ => wΛ (Lα Λ α) φ) (t α) φ : ((HH (inU q (U α)).ι).obj c')ˣ) : (HH (inU q (U α)).ι).obj c') - 1 ∈
        (a1 (inU q (U α)).ι).S c' :=
    fun α _ _ φ => W_mem (Lα Λ α) (eA σ α) (he_A Λ σ hσ α) (hn_A σ α) (t α) (ht α) φ
  obtain ⟨dA, hdA⟩ : ∃ dA : ∀ α, CH.Cn ((inU q (U α)).ι ⋙ G q 1) 1, ∀ α, dA α =
      dl (a1 (inU q (U α)).ι) (a2 (inU q (U α)).ι) (fun φ => tw (fun φ => wΛ (Lα Λ α) φ) (t α) φ) (hW α) := ⟨_, fun α => rfl⟩
  have dW : ∀ α : ι, CH.d ((inU q (U α)).ι ⋙ G q 1) 1 (dA α) = (resU (G q 1) (jU q U α)).pullC 2 f := by
    intro α
    rw [hdA]
    exact twisted_log_cocycle_d (Lα Λ α) ((resU (G q 1) (jU q U α)).pullC 2 f) (fun s => hval (s ⋙ ObjectProperty.ιOfLE (jU q U α))) (t α) (hW α)
  have hβ : ∀ α : ι, CH.d ((inU q (U α)).ι ⋙ G q 1) 1 ((resU (G q 1) (jU q U α)).pullC 1 bb + dA α) =
        (CH.Mor.restrict (G q 1) (inU q (U α)).ι).pullC 2 r := by
    intro α
    rw [map_add, CH.Mor.d_pullC, hbb, map_sub, dW, sub_add_cancel]
    rfl
  refine ⟨-1, fun α => (resU (G q 1) (jU q U α)).pullC 1 bb + dA α, hβ, ?_⟩
  intro α α' V h h' k k' u hu
  let W₁ : ∀ {c c' : (inU q V).FullSubcategory}, (c ⟶ c') → ((HH (inU q V).ι).obj c')ˣ :=
    fun φ => tw (fun φ => wΛ (Lα Λ α) φ) (t α) ((ObjectProperty.ιOfLE k).map φ)
  let W₂ : ∀ {c c' : (inU q V).FullSubcategory}, (c ⟶ c') → ((HH (inU q V).ι).obj c')ˣ :=
    fun φ => tw (fun φ => wΛ (Lα Λ α') φ) (t α') ((ObjectProperty.ιOfLE k').map φ)
  have hW₁ : ∀ {c c' : (inU q V).FullSubcategory} (φ : c ⟶ c'), ((W₁ φ : ((HH (inU q V).ι).obj c')ˣ) : (HH (inU q V).ι).obj c') - 1 ∈
      (a1 (inU q V).ι).S c' := fun φ => hW α ((ObjectProperty.ιOfLE k).map φ)
  have hW₂ : ∀ {c c' : (inU q V).FullSubcategory} (φ : c ⟶ c'), ((W₂ φ : ((HH (inU q V).ι).obj c')ˣ) : (HH (inU q V).ι).obj c') - 1 ∈
      (a1 (inU q V).ι).S c' := fun φ => hW α' ((ObjectProperty.ιOfLE k').map φ)
  let d₁ : CH.Cn ((inU q V).ι ⋙ G q 1) 1 := dl (a1 (inU q V).ι) (a2 (inU q V).ι) (fun φ => W₁ φ) hW₁
  let d₂ : CH.Cn ((inU q V).ι ⋙ G q 1) 1 := dl (a1 (inU q V).ι) (a2 (inU q V).ι) (fun φ => W₂ φ) hW₂
  have e₁ : (resU (G q 1) k).pullC 1 ((resU (G q 1) (jU q U α)).pullC 1 bb + dA α) =
      (resU (G q 1) (le_trans k (jU q U α))).pullC 1 bb + d₁ := by
    rw [map_add, hdA]
    rfl
  have e₂ : (resU (G q 1) k').pullC 1 ((resU (G q 1) (jU q U α')).pullC 1 bb + dA α') =
      (resU (G q 1) (le_trans k (jU q U α))).pullC 1 bb + d₂ := by
    rw [map_add, hdA]
    rfl
  have hz : CH.d ((inU q V).ι ⋙ G q 1) 1 ((resU (G q 1) k).pullC 1 ((resU (G q 1) (jU q U α)).pullC 1 bb + dA α) -
      (resU (G q 1) k').pullC 1 ((resU (G q 1) (jU q U α')).pullC 1 bb + dA α')) = 0 := by
    rw [map_sub, CH.Mor.d_pullC, CH.Mor.d_pullC, hβ, hβ, sub_eq_zero]
    rfl
  have e₃ : (resU (G q 1) k).pullC 1 ((resU (G q 1) (jU q U α)).pullC 1 bb + dA α) -
      (resU (G q 1) k').pullC 1 ((resU (G q 1) (jU q U α')).pullC 1 bb + dA α') = d₁ - d₂ := by
    rw [e₁, e₂, add_sub_add_left_eq_sub]
  have hx := e₃ ▸ hz
  refine ⟨hz, fun Λ' => ?_⟩
  have key : ∀ c : (inU q V).FullSubcategory,
      Ideal.Quotient.mk c.obj.J (show c.obj.B from Units.val (t α ((ObjectProperty.ιOfLE k).obj c))) *
        ev c.obj c.property (u : Sec q V) =
      Ideal.Quotient.mk c.obj.J (show c.obj.B from Units.val (t α' ((ObjectProperty.ιOfLE k').obj c))) := by
    intro c
    exact tau_ev' D c.property ((Lα Λ α).p ((ObjectProperty.ιOfLE k).obj c)) (σ α) (σ α') h h'
      ((ObjectProperty.ιOfLE k).obj c).property ((ObjectProperty.ιOfLE k').obj c).property (by simp [hσ])
      (he_A Λ σ hσ α ((ObjectProperty.ιOfLE k).obj c)) (he_A Λ σ hσ α' ((ObjectProperty.ιOfLE k').obj c))
      (t α ((ObjectProperty.ιOfLE k).obj c)) (t α' ((ObjectProperty.ιOfLE k').obj c))
      (ht α ((ObjectProperty.ιOfLE k).obj c)) (ht α' ((ObjectProperty.ιOfLE k').obj c)) (u : Sec q V) hu
  let t₁ : ∀ c : (inU q V).FullSubcategory, ((HH (inU q V).ι).obj c)ˣ := fun c => t α ((ObjectProperty.ιOfLE k).obj c)
  let t₂ : ∀ c : (inU q V).FullSubcategory, ((HH (inU q V).ι).obj c)ˣ := fun c => t α' ((ObjectProperty.ιOfLE k').obj c)
  let τ : ∀ c : (inU q V).FullSubcategory, ((HH (inU q V).ι).obj c)ˣ := fun c => t₁ c * (t₂ c)⁻¹
  let ũ : ∀ c : (inU q V).FullSubcategory, (HH (inU q V).ι).obj c := fun c => Λ'.v c (u : Sec q V)
  let gg : ∀ c : (inU q V).FullSubcategory, (HH (inU q V).ι).obj c := fun c => Λ'.v c (((-1 : ℤˣ) : ℤ) • (↑u⁻¹ : Sec q V))
  have hτ : ∀ {c c' : (inU q V).FullSubcategory} (φ : c ⟶ c'), W₁ φ = W₂ φ * (τ c' * (mu φ (τ c))⁻¹) := by
    intro c c' φ
    have e : mu φ (τ c) = mu φ (t₁ c) * (mu φ (t₂ c))⁻¹ := (map_mul _ _ _).trans (congrArg _ (map_inv _ _))
    rw [e]
    exact tw_id _ _ _ _ _
  have alg : ∀ c : (inU q V).FullSubcategory, _ := fun c => tau_alg (key c)
    (show Ideal.Quotient.mk c.obj.J (show c.obj.B from Units.val (t α' ((ObjectProperty.ιOfLE k').obj c))) *
      Ideal.Quotient.mk c.obj.J (show c.obj.B from Units.val (t α' ((ObjectProperty.ιOfLE k').obj c))⁻¹) = 1 by
      rw [← map_mul]
      exact (congrArg _ (Units.mul_inv (t α' ((ObjectProperty.ιOfLE k').obj c)))).trans (map_one _))
    (show ev c.obj c.property (u : Sec q V) * ev c.obj c.property (↑u⁻¹ : Sec q V) = 1 by
      rw [← map_mul, Units.mul_inv, map_one])
  have h1 : ∀ c, (τ c : (HH (inU q V).ι).obj c) * ũ c - 1 ∈ (a1 (inU q V).ι).S c := by
    intro c
    refine J_le _ c (Ideal.Quotient.eq.1 ?_)
    exact mk3 c.obj.J (Units.val (t₁ c)) (Units.val (t₂ c)⁻¹) (ũ c) _ (alg c).1 (Λ'.hv c _)
  have h2 : ∀ c, gg c + (τ c : (HH (inU q V).ι).obj c) ∈ (a1 (inU q V).ι).S c := by
    intro c
    refine J_le _ c (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    have e : (((-1 : ℤˣ) : ℤ) • (↑u⁻¹ : Sec q V)) = -(↑u⁻¹ : Sec q V) := by simp
    refine mk2 c.obj.J (Units.val (t₁ c)) (Units.val (t₂ c)⁻¹) (gg c) _ ?_ (alg c).2
    refine (Λ'.hv c _).trans ?_
    rw [e, map_neg]
  have rep := form_rep (a1 (inU q V).ι) (a2 (inU q V).ι) (hab1 _) (fun φ => W₁ φ) (fun φ => W₂ φ) hW₁ hW₂ τ hτ ũ gg h1 h2 hx
  have ez : Λ'.form (((-1 : ℤˣ) : ℤ) • (↑u⁻¹ : Sec q V)) ![(u : Sec q V)] = _ := funext (form_one Λ' _ _)
  rw [ez, cls_congr _ e₃ hz hx]
  exact rep
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
