-- Prove2me | solution 1 for GlobalTheory.DefU.iSup_range_weight_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:45:57.513078+00:00
-- url     : https://prove2.me/submissions/61273e36-dc6b-4c16-a983-f8c021beb1a4

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanUnitaryPointsEquivUnitaryGroup
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_c5.hex_5c.Thm_GlobalTheory_Branching_isIrreducible_smallRep_unitary
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_CuspMult_isIrreducible_comp_mulEquiv
import Theorems.hex_bc.hex_b8.Thm_GlobalTheory_CuspRep_CompUniq_isotypic
import Theorems.hex_5c.hex_41.Thm_GlobalTheory_DefU_AutSub_isIrreducible_rep
import Theorems.hex_6a.hex_11.Thm_GlobalTheory_DefU_exists_embRet
import Theorems.hex_fe.hex_ac.Thm_GlobalTheory_EmbUnitary_exists_equiv_unitaryGroup
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU
namespace GlobalTheory.DefU
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : AutSub E n) (τ : E →+* ℂ) (lam : DomWeight n), HasWeightAt π.V τ lam → (⨆ f : Representation.IntertwiningMap ((GlobalTheory.Branching.sqRep ℂ n lam).comp ((cEmb τ).comp (embU n τ).subtype)) (π.rep.comp (embU n τ).subtype), LinearMap.range f.toLinearMap) = ⊤ := by
  intro E _ _ _ n π τ lam h
  obtain ⟨-, f, hf0, hfm, hf⟩ := h
  obtain ⟨e, he⟩ := GlobalTheory.EmbUnitary.exists_equiv_unitaryGroup E n τ
  obtain ⟨r, -, -, hr⟩ := GlobalTheory.DefU.exists_embRet E n τ
  have heq : (GlobalTheory.Branching.sqRep ℂ n lam).comp ((cEmb τ).comp (embU n τ).subtype) =
      (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam).comp e.toMulEquiv.toMonoidHom := by
    ext x : 1
    change GlobalTheory.Branching.sqRep ℂ n lam (cEmb τ (x : UA E n)) =
      GlobalTheory.Branching.sqRep ℂ n lam (GlobalTheory.Branching.unitaryIncl n (e x))
    rw [he]
  have hσ : Representation.IsIrreducible ((GlobalTheory.Branching.sqRep ℂ n lam).comp ((cEmb τ).comp (embU n τ).subtype)) := by
    rw [heq]
    exact GlobalTheory.CuspMult.isIrreducible_comp_mulEquiv _ e.toMulEquiv
      (GlobalTheory.Branching.isIrreducible_smallRep_unitary n lam)
  let F : Representation.IntertwiningMap ((GlobalTheory.Branching.sqRep ℂ n lam).comp ((cEmb τ).comp (embU n τ).subtype))
      (π.rep.comp (embU n τ).subtype) :=
    ⟨f.codRestrict π.V hfm, fun x => LinearMap.ext fun v => Subtype.ext (hf x v)⟩
  have hF0 : F ≠ 0 := fun h0 =>
    hf0 (LinearMap.ext fun v => congrArg Subtype.val (DFunLike.congr_fun h0 v))
  exact (GlobalTheory.CuspRep.CompUniq.isotypic (UA E n) (embU n τ) π.V _ _ π.rep (embU n τ).subtype _ _
    π.isIrreducible_rep hσ hσ (fun g => ⟨r g, fun y => hr g y⟩) F hF0).1
end GlobalTheory.DefU
