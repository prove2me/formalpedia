-- Prove2me | solution 2 for GlobalTheory.TermLat.hyperbolicQuotientLift_mem_of_perp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:15:31.11766+00:00
-- url     : https://prove2.me/submissions/33e55f9d-57f1-414a-b646-8051661b0085

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Theorems.hex_32.hex_f9.Thm_GlobalTheory_TermLat_prF_es
import Theorems.hex_cd.hex_32.Thm_GlobalTheory_TermLat_prF_prF
import Theorems.hex_a0.hex_e6.Thm_GlobalTheory_TermLat_rho_mkW
import Theorems.hex_88.hex_01.Thm_GlobalTheory_TermLat_mkW_prF
import Theorems.hex_24.hex_1f.Thm_GlobalTheory_TermLat_mem_LamStd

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
namespace GlobalTheory.TermLat
theorem _root_.solution {L : Submodule M.L.O (H.Wb Fr.f)} (y : ↥(H.perp (H.X Fr.f)))
    (hy : H.mkW Fr.f y ∈ L) : rho Fr (H.mkW Fr.f y) ∈ Fr.LamStd L := by
  rw [rho_mkW]
  exact mem_LamStd Fr (fun b => by rw [prF_es]; exact M.L.O.zero_mem)
    (fun b => by rw [prF_e]; exact M.L.O.zero_mem)
    ⟨Fr.prF y, prF_perp Fr y⟩ (prF_prF Fr y).symm (by rw [mkW_prF]; exact hy)
end GlobalTheory.TermLat
