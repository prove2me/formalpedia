-- Prove2me | solution 1 for GlobalTheory.Unfold.AdmGlued.frame_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:26:12.147658+00:00
-- url     : https://prove2.me/submissions/56fb0792-4b75-42e9-996b-179ae6dad689

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_fe.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralRowFrameMapIsometry
import Definitions.hex_e8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueFrameCongruencesUnitriangularIntegralStatement
import Definitions.hex_53.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedFrameCongruentUnitriangularAtPrimesStatement
import Definitions.hex_25.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedTermFrameAdmissibleIntegral
import Theorems.hex_15.hex_7a.Thm_GlobalTheory_Unfold_AdmGlued_localization_mono
import Theorems.hex_c5.hex_75.Thm_P2M_GlobalTheory_Unfold_AdmGlued_mem_localization_of_mem__122f45542814
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.AdmGlued
theorem solution {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D) (h : IsRowLat D F0 Λ)
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)) (hP : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal)
    (a : Fin (D.R.rS + 1)) : frame (lf D F0) a ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal Λ) := by
  obtain ⟨-, ⟨-, -, hlift, hconv⟩, -⟩ := h
  refine Fin.lastCases ?_ (fun i => ?_) a
  · have hz : (lf D F0).fl.z ∈ Λ := hlift.1
    have e : frame (lf D F0) (Fin.last D.R.rS) = (lf D F0).fl.z := by simp [frame, FlagG.fvec]
    rw [e]
    exact mem_localization_of_mem' P hz
  · obtain ⟨c, -, hc1, heq⟩ := hconv.1 P
    have e : frame (lf D F0) i.castSucc = (lf D F0).fl.e i := by simp [frame, FlagG.fvec]
    rw [e]
    have hmem : (lf D F0).fl.e i ∈ Submodule.span (𝓞 D.host.E) (Set.range fun a => c a • (lf D F0).fl.e a) := by
      have := Submodule.subset_span (R := 𝓞 D.host.E) ⟨i, rfl⟩ (s := Set.range fun a => c a • (lf D F0).fl.e a)
      simpa [hc1 hP i] using this
    have h1 := mem_localization_of_mem' P hmem
    rw [← heq] at h1
    exact localization_mono P inf_le_left h1
