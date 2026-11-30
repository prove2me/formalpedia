-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaData.exists_twist_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:46.784479+00:00
-- url     : https://prove2.me/submissions/7bf7ef86-fcd1-49d2-9b63-35f34bf12937

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsChartUnit
import Definitions.hex_8e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPullbackNonzeroOnClosedFibreStatement
import Definitions.hex_00.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTwistSections
import Theorems.hex_73.hex_54.Thm_GlobalTheory_ZH_ThetaData_valR_eq_gs
import Theorems.hex_f2.hex_b0.Thm_GlobalTheory_ZH_ThetaData_crd_of_chartSec
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_43.hex_63.Thm_GlobalTheory_gs_chartSec
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_6c.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_invGen
import Theorems.hex_1b.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_pullGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ThetaData
namespace GlobalTheory.ZH.ThetaData
theorem _root_.solution {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} (hL : L.IsLB) {T : Over S}
    {ψ : T ⊗ A ⟶ T ⊗ A} {m : T ⊗ A ⟶ A} {hm : ψ ≫ snd T A = m} {a : ℤ}
    {α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, m.left] ![a, -1])} (hα : α.IsGen) {J : Type}
    (s : J → LB.Sec (LPow A L a T)) (th : LB.Sec (LPow A L 1 T)) (i₀ : J)
    (H : IsTwistPull A L ψ m hm a 1 α th (s i₀)) {Y : Scheme.{0}} (κ : Y ⟶ (T ⊗ A).left) (F : Y ⟶ A.left)
    (hF : κ ≫ (snd T A).left = F) (n : Y ⟶ Y) (hn : n ≫ κ = κ ≫ ψ.left) :
    ∃ (θ : (L.pull F).Sec) (t : J → ((L.pull F).pull n).Sec),
      (∀ (K : Type) [Field K] (x : Sp K ⟶ Y) (v : J → K), Crd _ t x v → Crd (LPow A L a T) s (x ≫ κ) v) ∧
      ∀ (y : Y) (j : (L.pull F).ι), n y ∈ (L.pull F).U j →
        gs (𝟙 Y) y _ ((t i₀).f (fun _ => j)) = gs n y _ (θ.f j) := by
  have e : κ ≫ m.left = n ≫ F := by
    rw [← hm, Over.comp_left, ← Category.assoc, ← hn, Category.assoc, hF]
  obtain ⟨θ, hθ⟩ := exists_sec hL (φ := fun _ : Fin 1 => F) (ε := fun _ => 1) (φ' := fun _ : PUnit => F)
    (ε' := fun _ => 1) (fun U _ h => by simp)
    (VVRank.pullTo (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => 1) th κ (fun _ => hF))
  have hu := LB.isGen_invGen L _ _ _ (LB.isGen_pullGen L _ _ α hα κ)
  have hσ : ∀ j, ∃ σ : (L.pull (n ≫ F)).Sec, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (I), Good L z I →
      sval (φ := fun _ : PUnit => n ≫ F) (ε := fun _ => 1) σ r z I =
        VVRank.sv A (s j) (r ≫ κ) z I * ((val α (r ≫ κ) z I)⁻¹).val := by
    intro j
    obtain ⟨σ, hσ⟩ := exists_sec hL (φ' := fun _ : PUnit => n ≫ F) (ε' := fun _ => 1)
      (fun U _ h => by simp [Fintype.prod_sum_type, e])
      (pullMulSec (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => a) (s j) κ _ hu)
    refine ⟨σ, fun Z r z I hI => (hσ Z r z I hI).trans ((sval_pullMulSec _ κ _ hu r z hI).trans ?_)⟩
    rw [val_inv, val_pull hI]
  choose σ hσ using hσ
  let c := chartPullLinComb L F (fun _ : PUnit => n) (fun _ : PUnit => n ≫ F) (fun _ => 1) (𝟙 Y)
    (fun _ => (Category.id_comp _).symm)
  refine ⟨θ, fun j => chartSec c (σ j), fun K _ x v hv => ?_, fun y j hj => ?_⟩
  · obtain ⟨l, u, hl, hv⟩ := crd_of_chartSec c σ x v hv
    rw [Category.comp_id] at hl hv
    have m₁ := (CrdCalc.top_le_iff _ _).1 hl
    obtain ⟨I, hI, eI⟩ := exists_good L hL (IsLocalRing.closedPoint K : Sp K) (fun _ : PUnit => x ≫ n ≫ F) l
      (fun _ _ _ => rfl) (fun k => Set.mem_iInter.1 m₁ k)
    have m₂ := hI.mem (fun _ : Fin 1 => (snd T A).left) (x ≫ κ)
    refine ⟨fun _ => I ((x ≫ κ) ≫ (snd T A).left), u * Units.map (stalkClosedPointIso (CommRingCat.of K)).hom.hom.toMonoidHom
      (val α (x ≫ κ) _ I)⁻¹, (CrdCalc.top_le_iff _ _).2 m₂, fun j => ?_⟩
    have e₁ := (sval_of (φ := fun _ : PUnit => n ≫ F) (ε := fun _ => 1) (σ j) x _ I l eI).symm.trans (hσ j _ x _ I hI)
    refine (hv j).trans ?_
    refine (congrArg (_ * ·) ((valR_eq_gs x _ m₁ _).trans ((congrArg _ e₁).trans (map_mul _ _ _)))).trans ?_
    rw [Units.val_mul, _root_.mul_assoc, _root_.mul_comm (Units.val (Units.map _ _))]
    exact congrArg (fun q => (u : K) * (q * _)) (valR_eq_gs (x ≫ κ) _ m₂ _).symm
  · have m₁ : (n ≫ F) y ∈ L.U (j PUnit.unit) := mem_pull (F := F).1 hj
    obtain ⟨I, hI, eI⟩ := exists_good L hL y (fun _ : PUnit => n ≫ F) j (fun _ _ _ => rfl) (fun k => m₁)
    refine (gs_chartSec c (σ i₀) (𝟙 Y) y (fun _ => j) (mem_pull (F := n).2 hj)).trans ?_
    have e₁ := (sval_of (φ := fun _ : PUnit => n ≫ F) (ε := fun _ => 1) (σ i₀) (𝟙 Y ≫ 𝟙 Y) y I j
      (fun k => by simpa using eI k)).symm.trans (hσ i₀ _ _ _ I hI)
    have e₂ := (sval_of (φ := fun _ : PUnit => F) (ε := fun _ => 1) θ n y I j eI).symm.trans
      ((hθ _ n y I hI).trans (VVRank.sval_pullTo _ _ _ _ _ hI))
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    rw [VVRank.sv_of_isTwistPull A H _ y hI, mul_right_comm, Units.mul_inv, _root_.one_mul, hn]
    simp only [Category.id_comp]
end GlobalTheory.ZH.ThetaData
