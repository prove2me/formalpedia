-- Prove2me | solution 2 for GlobalTheory.HerrExtUnit.over_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:14:02.554151+00:00
-- url     : https://prove2.me/submissions/cd50d734-bf4b-4c3f-b39c-8b8ade4e1c08

import Mathlib
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlWcbInjective
import Definitions.hex_8d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulCocycle
import Theorems.hex_a7.hex_80.Thm_GlobalTheory_HerrExtUnit_exists_unit
import Theorems.hex_6f.hex_85.Thm_GlobalTheory_HerrExtUnit_smul_cocycle
import Theorems.hex_cc.hex_eb.Thm_GlobalTheory_HerrExtUnit_smul_proj
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_bd.hex_31.Thm_GlobalTheory_Decompl_fontaine_and_decompletion
import Theorems.hex_f6.hex_2a.Thm_GlobalTheory_ExtDict_dict_K
import Theorems.hex_76.hex_b6.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_exists_unit
import Theorems.hex_e2.hex_04.Thm_Reformulated_AutPerF_IsPrimitive_exists_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation TensorProduct
open GlobalTheory GlobalTheory.HerrExtUnit
namespace GlobalTheory.HerrExtUnit
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) :
    Formalism.MainNotions.ElementDenominator.coreHerrExtΔ (sit D.loc HW l (D.locA l) K s LL h).W := by
  intro _ hp T Tp ι π _ _ c hc hE e he
  obtain ⟨hS, et, het, hgen, hcoc⟩ := hE
  obtain ⟨u, hu⟩ := exists_unit D HW F l K s LL h e ⟨π.f et, π.T_le _ het⟩ he.1 he.2.1 hgen
  refine ⟨u, fun x a hδ hx y z hyz h1 h2 => ?_⟩
  have key := GlobalTheory.ExtDict.dict_K D HW F (GlobalTheory.Decompl.fontaine_and_decompletion D HW F) l K s LL h
    (fun h2 => absurd h2 hp) T Tp _ ι π hS (sit D.loc HW l (D.locA l) K s LL h).W.one_triv
    ((u.1 * a) • ⟨et, het⟩) ((u.1 * a) • ⟨π.f et, π.T_le _ het⟩) x
    (smul_proj _ π et _) (by rw [hx]; exact hu a) hδ ⟨(y, z), hyz⟩ h1 h2
    ((u.1 * a) • ⟨c, hc⟩)
    (fun g => smul_cocycle _ ι _ g et (hcoc g) _)
  exact key.trans (Submodule.Quotient.mk_smul _ _ _)
end GlobalTheory.HerrExtUnit
