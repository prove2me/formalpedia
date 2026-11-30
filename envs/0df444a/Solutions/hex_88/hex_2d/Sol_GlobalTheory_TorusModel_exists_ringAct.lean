-- Prove2me | solution 1 for GlobalTheory.TorusModel.exists_ringAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:45.199936+00:00
-- url     : https://prove2.me/submissions/9eec8459-6470-40eb-9c70-1254c35e2274

import Mathlib
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Theorems.hex_c8.hex_88.Thm_GlobalTheory_TorusModel_isAdd_unique
import Theorems.hex_cd.hex_0b.Thm_GlobalTheory_TorusModel_isPull_unique
import Theorems.hex_d0.hex_a4.Thm_GlobalTheory_TorusModel_isSmulPt_smulPt
import Theorems.hex_e9.hex_0a.Thm_GlobalTheory_TorusModel_smulPt_pull
import Theorems.hex_f0.hex_12.Thm_GlobalTheory_TorusModel_smulPt_add
import Theorems.hex_eb.hex_03.Thm_GlobalTheory_TorusModel_one_smulPt
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_TorusModel_mul_smulPt
import Theorems.hex_36.hex_d6.Thm_GlobalTheory_TorusModel_add_smulPt
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Spec (CommRingCat.of R))}
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
include hG
namespace GlobalTheory.TorusModel
theorem _root_.solution {H : Over (Spec (CommRingCat.of R))} [GrpObj H] [IsCommMonObj H]
    {Φ : ∀ T, (T ⟶ H) ≃ GtPt D T} (h : Represents Φ) :
    ∃ ρ : RingAct H O, ∀ (a : O) (T) (x : T ⟶ H), IsSmulPt oa a (Φ T x) (Φ T (x ≫ ρ.act a)) := by
  let act : O → (H ⟶ H) := fun a => (Φ H).symm (smulPt hG oa a (Φ H (𝟙 H)))
  have key : ∀ (a : O) {T} (x : T ⟶ H), Φ T (x ≫ act a) = smulPt hG oa a (Φ T x) := fun a T x => by
    have e₁ := h.1 T H x (act a)
    have e₂ := smulPt_pull hG oa a x (h.1 T H x (𝟙 H))
    rw [Category.comp_id] at e₂
    rw [Equiv.apply_symm_apply] at e₁
    exact isPull_unique e₁ e₂
  have mul : ∀ (a : O) {T} (x x' : T ⟶ H), (x * x') ≫ act a = (x ≫ act a) * (x' ≫ act a) := fun a T x x' => by
    have e₁ := h.2 T (x ≫ act a) (x' ≫ act a)
    rw [key, key] at e₁
    exact (Φ T).injective ((key a _).trans (isAdd_unique (smulPt_add hG oa a (h.2 T x x')) e₁))
  refine ⟨⟨act, fun a => ⟨?_, ?_⟩, ?_, fun a b => ?_, fun a b => ?_⟩, fun a T x => ?_⟩
  · have e := mul a (1 : 𝟙_ _ ⟶ H) 1
    rw [_root_.mul_one] at e
    have e' := mul_eq_left.1 e.symm
    simpa [Hom.one_def] using e'
  · have e := mul a (fst H H) (snd H H)
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp] at e
    rw [e]
    congr 1
  · exact (Φ H).injective (by rw [← Category.id_comp (act 1), key, one_smulPt])
  · exact (Φ H).injective (by
      rw [← Category.id_comp (act (a * b)), key, mul_smulPt, key, ← Category.id_comp (act b), key])
  · have e₁ := h.2 H (act a) (act b)
    have k := fun a => (congrArg (Φ H) (Category.id_comp (act a))).symm.trans (key a (𝟙 H))
    rw [k, k] at e₁
    exact (Φ H).injective ((k _).trans (isAdd_unique (add_smulPt hG oa a b _) e₁))
  · rw [key]
    exact isSmulPt_smulPt hG oa a _
end GlobalTheory.TorusModel
