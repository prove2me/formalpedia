-- Prove2me | solution 1 for GlobalTheory.StdPar.UnipCrit.mem_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:54:49.539729+00:00
-- url     : https://prove2.me/submissions/16a78b27-f0e1-4733-ba42-368064118083

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicColumnStable
import Theorems.hex_fb.hex_70.Thm_GlobalTheory_StdPar_UnipCrit_colSpan_mono
import Theorems.hex_74.hex_a7.Thm_GlobalTheory_StdPar_UnipCrit_colPerp_anti
import Theorems.hex_ef.hex_b2.Thm_GlobalTheory_StdPar_UnipCrit_mulVec_mem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.UnipCrit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {r : ℕ}
namespace GlobalTheory.StdPar.UnipCrit
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X : Matrix (Fin n) (Fin r) E)
    (S : Finset (Fin r)), (∀ k ∈ S, ∀ i ≤ k, i ∈ S) → ∀ i ∈ S, ∀ h : GAd σ J,
    (∀ h' ∈ ({h, h⁻¹} : Set (GAd σ J)),
      (∀ j : Fin r, (matHom _ σ J h').1 *ᵥ (adMat F X)ᵀ j - (adMat F X)ᵀ j ∈ GlobalTheory.StdPar.colSpan F X {l | l < j ∧ l ≤ i}) ∧
      ∀ y ∈ GlobalTheory.StdPar.colPerp σ J X {l | l ≤ i}, (matHom _ σ J h').1 *ᵥ y - y ∈ GlobalTheory.StdPar.colSpan F X {l | l ≤ i}) →
    h ∈ GlobalTheory.StdPar.unip σ J X S := by
  intro F E _ _ _ _ _ σ n J r X S hS i hi h H
  obtain ⟨h1, h2⟩ := H h (Or.inl rfl)
  obtain ⟨h3, -⟩ := H h⁻¹ (Or.inr rfl)
  have e : ∀ y, (matHom _ σ J h⁻¹).1 *ᵥ (matHom _ σ J h).1 *ᵥ y = y := fun y => by
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]
  have key : ∀ I : Set (Fin r), (∀ l ∈ I, ∀ m < l, m ∈ I) → ∀ y,
      y ∈ GlobalTheory.StdPar.colSpan F X I ↔ (matHom _ σ J h).1 *ᵥ y ∈ GlobalTheory.StdPar.colSpan F X I := fun I hI y =>
    ⟨mulVec_mem X _ i h1 I hI y, fun hy => by
      have := mulVec_mem X _ i h3 I hI _ hy
      rwa [e] at this⟩
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun j => ⟨key _ ?_, fun y hy => ?_⟩, key _ ?_, fun y hy => ?_⟩
  · rintro l ⟨k, hk, hlk, hkj⟩ m hm
    exact ⟨k, hk, hm.le.trans hlk, hkj⟩
  · unfold GlobalTheory.StdPar.colSpan at hy
    rw [Set.image_singleton, Submodule.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    rw [mulVec_smul, ← smul_sub]
    refine Submodule.smul_mem _ a (colSpan_mono X ?_ (h1 j))
    rintro m ⟨hmj, hmi⟩
    exact ⟨m, hS i hi m hmi, le_rfl, hmj⟩
  · rintro l ⟨k, hk, hlk⟩ m hm
    exact ⟨k, hk, hm.le.trans hlk⟩
  · have hsub : {l : Fin r | l ≤ i} ⊆ {l | ∃ k ∈ S, l ≤ k} := fun l hl => ⟨i, hi, hl⟩
    exact colSpan_mono X hsub (h2 y (colPerp_anti σ J X hsub hy))
end GlobalTheory.StdPar.UnipCrit
