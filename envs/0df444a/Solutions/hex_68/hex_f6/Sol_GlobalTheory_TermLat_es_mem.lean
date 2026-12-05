-- Prove2me | solution 1 for GlobalTheory.TermLat.es_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:44.376473+00:00
-- url     : https://prove2.me/submissions/407ca909-d9cf-4d1f-8c53-3db6f6e09d7c

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Theorems.hex_07.hex_23.Thm_GlobalTheory_TermLat_h_es_es
import Theorems.hex_24.hex_1f.Thm_GlobalTheory_TermLat_mem_LamStd
import Theorems.hex_ac.hex_0e.Thm_GlobalTheory_TermLat_prF_es_self
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
private theorem portHelper824efedab383 (a b : Fin r) : H.h (Fr.e a) (Fr.es b) = if a = b then 1 else 0 := Fr.h_es a b
end GlobalTheory.TermLat
end
end


section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
private theorem portHelper3ed26abf1475 (a b : Fin r) : H.h (Fr.es a) (Fr.e b) = if b = a then 1 else 0 := by
  rw [H.h_herm, GlobalTheory.TermLat.portHelper824efedab383]; split_ifs <;> simp
end GlobalTheory.TermLat
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)

theorem solution (L : Submodule M.L.O (H.Wb Fr.f)) (a : Fin r) : Fr.es a ∈ Fr.LamStd L := mem_LamStd Fr (fun b => by rw [h_es_es]; exact M.L.O.zero_mem)
    (fun b => by rw [GlobalTheory.TermLat.portHelper3ed26abf1475]; split_ifs; exacts [M.L.O.one_mem, M.L.O.zero_mem]) 0
    (by rw [prF_es_self]; rfl) (by rw [map_zero]; exact L.zero_mem)
