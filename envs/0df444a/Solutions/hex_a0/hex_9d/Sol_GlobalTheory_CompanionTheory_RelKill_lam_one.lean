-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.lam_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:48:01.394328+00:00
-- url     : https://prove2.me/submissions/264680b3-57be-499b-990d-08d9e8bba010

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_CompanionTheory_RelKill_lin_ext
import Theorems.hex_fc.hex_c5.Thm_GlobalTheory_CompanionTheory_RelKill_lin_out
import Theorems.hex_87.hex_8a.Thm_GlobalTheory_CompanionTheory_RelKill_lin_in
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K : Type} [CommRing K]
variable {A : Type} [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution (hDW : DWedge) (hDL : DLog) {a : ℕ} {H₂ X₂ H₃ X₃ : Type*} [AddCommGroup H₂] [Module K H₂]
    [AddCommGroup X₂] [Module K X₂] [AddCommGroup H₃] [Module K H₃] [AddCommGroup X₃] [Module K X₃] (hFL : FormLaws)
    (i₂ : H₂ →ₗ[K] X₂) (i₃ : H₃ →ₗ[K] X₃) (e₂ : Om K A a →ₗ[K] X₂) (e₃ : Om K A (a + 1) →ₗ[K] X₃)
    (he₂ : Function.Bijective e₂) (hi₃ : Function.Injective i₃) (I : Ideal A)
    (hr₂ : ∀ ω, e₂ ω ∈ LinearMap.range i₂ ↔ ω ∈ relOm K I a)
    (hr₃ : ∀ ω, e₃ ω ∈ LinearMap.range i₃ ↔ ω ∈ relOm K I (a + 1)) (f : A) (hI : I = Ideal.span {f})
    (hnz : ∀ ω : Om K A (a + 1), f • ω = 0 → ω = 0) (c : ℤ) :
    ∃ l : H₂ →ₗ[K] H₃, ∀ (y : H₂) (ω : Om K A a) (η : Om K A (a + 1)) (w : Om K A a →ₗ[A] Om K A (a + 1)),
      (∀ g₀ (g : Fin a → A), w (form K g₀ g) = form K g₀ (Fin.cons f g)) → i₂ y = e₂ ω → f • η = w ω →
      i₃ (l y) = e₃ (c • η) := by
  subst hI
  obtain ⟨w₀, hw₀⟩ := hDW K A a f
  have hex := hDL K A a f hnz w₀ hw₀
  have uniq : ∀ η η' : Om K A (a + 1), f • η = f • η' → η = η' := fun η η' h =>
    sub_eq_zero.1 (hnz _ (by rw [smul_sub, h, sub_self]))
  let N := (relOm K (Ideal.span {f}) a).restrictScalars K
  let N' := (relOm K (Ideal.span {f}) (a + 1)).restrictScalars K
  have hch : ∀ ω : N, ∃ η : N', f • (η : Om K A (a + 1)) = w₀ ω.1 := fun ω => by
    obtain ⟨η, ⟨h1, h2⟩, -⟩ := hex ω.1 ω.2
    exact ⟨⟨η, h1⟩, h2⟩
  choose T hT using hch
  let TL : N →ₗ[K] N' :=
    { toFun := T
      map_add' := fun x y => Subtype.ext (uniq _ _ (by
        change f • ((T (x + y) : N') : Om K A (a + 1)) = f • (((T x : N') : Om K A (a + 1)) + (T y : N'))
        rw [smul_add, hT, hT, hT]
        exact map_add w₀ _ _))
      map_smul' := fun r x => Subtype.ext (uniq _ _ (by
        change f • ((T (r • x) : N') : Om K A (a + 1)) = f • (r • ((T x : N') : Om K A (a + 1)))
        rw [smul_comm f r, hT, hT]
        exact LinearMap.map_smul_of_tower w₀ r x.1)) }
  obtain ⟨g, hg⟩ := lin_out i₂ e₂ N he₂ hr₂
  obtain ⟨g', hg'⟩ := lin_in i₃ e₃ N' hi₃ hr₃
  refine ⟨g' ∘ₗ (c • TL) ∘ₗ g, fun y ω η w hw hy hη => ?_⟩
  have hww : w = w₀ := by
    have := lin_ext (K := K) hFL (w.restrictScalars K) (w₀.restrictScalars K) (fun g₀ v => by
      simp [hw, hw₀])
    exact LinearMap.ext fun x => LinearMap.congr_fun this x
  subst hww
  have hgy : (g y : Om K A a) = ω := he₂.1 ((hg y).trans hy)
  have hTy : ((T (g y) : N') : Om K A (a + 1)) = η := uniq _ _ (by rw [hT, hη, hgy])
  change i₃ (g' (c • T (g y))) = _
  rw [hg']
  congr 1
  rw [← hTy]
  rfl
end GlobalTheory.CompanionTheory.RelKill
