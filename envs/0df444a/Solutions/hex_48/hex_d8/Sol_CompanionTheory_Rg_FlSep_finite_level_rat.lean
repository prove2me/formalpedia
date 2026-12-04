-- Prove2me | solution 1 for CompanionTheory.Rg.FlSep.finite_level_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:53:24.48257+00:00
-- url     : https://prove2.me/submissions/05baf93c-7f4b-4e14-ad99-6f6ab871c128

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_3e.hex_b2.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_DenseRangeOfNotIsReal
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7d.hex_a2.Def_Formalism_LocalToGlobal_IndefiniteReal_CoreTExist
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a2.hex_50.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_StabOfMemLevelOpen
import Theorems.hex_d5.hex_b7.Thm_CompanionTheory_Rg_FlSep_isTotDef_of_posDef
import Theorems.hex_19.hex_d4.Thm_CompanionTheory_Rg_FlSep_stab_of_mem_levelOpen
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_e0.hex_3e.Thm_Formalism_UG_Final_StabFinite
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped TensorProduct Matrix Pointwise
noncomputable section
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.FlSep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace CompanionTheory.Rg.FlSep
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hp : CompanionTheory.Rg.Fl.IsPosDef σ J)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] :
    {γ : GRat σ J | ratEmb σ J γ ∈ levelOpen σ J L}.Finite := by
  have hfg : L.FG := Submodule.IsLattice.fg (A := E)
  have hfin : Finite (Formalism.UG.level (σ : E →+* E) J L) := Formalism.UG.Final.StabFinite F E (Fin n) σ J
    (fun τ => RingHom.ext fun x => h.2.2.2 τ x) (by
      ext i j
      exact hJ.1 i j)
    (isUnit_iff_ne_zero.2 hJ.2) (isTotDef_of_posDef h hJ hp) L
    (Module.Finite.iff_fg.2 hfg) Submodule.IsLattice.span_eq_top
  let f : {γ : GRat σ J | ratEmb σ J γ ∈ levelOpen σ J L} → Formalism.UG.level (σ : E →+* E) J L :=
    fun γ => ⟨γ.1.1, γ.1.2, fun x => stab_of_mem_levelOpen h γ.2 x⟩
  have hf : Function.Injective f := fun a b e => Subtype.ext (Subtype.ext (congrArg (fun y : Formalism.UG.level (σ : E →+* E) J L => y.1) e))
  haveI := Finite.of_injective f hf
  exact Set.toFinite _
end CompanionTheory.Rg.FlSep
