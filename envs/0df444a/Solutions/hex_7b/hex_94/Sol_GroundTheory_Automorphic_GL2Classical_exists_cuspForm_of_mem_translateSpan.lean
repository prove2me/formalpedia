-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_cuspForm_of_mem_translateSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:29:35.320479+00:00
-- url     : https://prove2.me/submissions/e08c6575-4280-44aa-817c-b3c73666c1b3

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
import Definitions.hex_58.hex_30.Def_GroundTheory_AutomorphicForms_GL2Classical_UnitaryEigenSpan
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Theorems.hex_3d.hex_ef.Thm_GroundTheory_Automorphic_GL2Classical_descend_mem_holoBddSpace
import Theorems.hex_8f.hex_d1.Thm_GroundTheory_Automorphic_GL2Classical_isWeightLevel_of_mem_translateSpan
import Theorems.hex_1e.hex_cc.Thm_GroundTheory_Automorphic_GL2Classical_exists_cuspForm_of_liftEquiv_mem_cuspForms
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_69.hex_91.Thm_GroundTheory_Automorphic_GL2Classical_translateSpan_le_cuspForms
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply



set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace Manifold NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {ψ : AdelicGL ℚ 2 → ℂ} (hψ : ψ ∈ translateSpan (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ))
    (hK : ∀ u ∈ Gamma0Level N, finRightRep u ψ = ψ) :
    ∃ F : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k,
      (liftEquiv N k F.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) = ψ := by
  have hW := isWeightLevel_of_mem_translateSpan f.toSlashInvariantForm hψ hK
  set Fs := (liftEquiv N k).symm ⟨ψ, hW⟩
  have hFs : (Fs : ℍ → ℂ) = descend k ψ := funext fun z => liftEquiv_symm_apply _ z
  have hmem : descend k ψ ∈ holoBddSpace k := descend_mem_holoBddSpace (CuspForm.toModularFormₗ f) hψ
  let Fm : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k :=
    { toSlashInvariantForm := Fs
      holo' := by
        change MDiff (Fs : ℍ → ℂ)
        rw [hFs]
        exact hmem.1
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
        obtain ⟨σ, rfl⟩ := hc
        rw [OnePoint.isBoundedAt_iff rfl]
        change IsBoundedAtImInfty ((Fs : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ σ)
        rw [hFs]
        exact hmem.2 σ }
  have hlift : liftEquiv N k Fm.toSlashInvariantForm = ⟨ψ, hW⟩ := (liftEquiv N k).apply_symm_apply _
  obtain ⟨F, hF⟩ := exists_cuspForm_of_liftEquiv_mem_cuspForms Fm (by
    rw [hlift]
    exact translateSpan_le_cuspForms f hψ)
  refine ⟨F, ?_⟩
  have : F.toSlashInvariantForm = Fm.toSlashInvariantForm := SlashInvariantForm.ext fun z => congrFun hF z
  rw [this, hlift]
end GroundTheory.Automorphic.GL2Classical
