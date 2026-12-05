-- Prove2me | solution 1 for GlobalTheory.WitCong.dvd_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:47:11.483103+00:00
-- url     : https://prove2.me/submissions/e328efd7-8cfc-49fa-824c-45eec0eacdc8

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_fc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdmissibilityWitnessesCongrModThetaLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WitCong
open IsDedekindDomain Formalism.L2.SG.Pf.BBTie
theorem solution {E : Type} [Field E] [NumberField E] {g c : 𝓞 E} (hg : g ≠ 0)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), g ∈ P.asIdeal → ∃ s, s ∉ P.asIdeal ∧ g ∣ s * c) : g ∣ c := by
  classical
  let J : Ideal (𝓞 E) := Submodule.comap (LinearMap.mulRight (𝓞 E) c) (Ideal.span {g})
  have hJ : ∀ s, s ∈ J ↔ g ∣ s * c := fun s => by
    simp [J, Submodule.mem_comap, Ideal.mem_span_singleton]
  by_contra hnd
  have hJtop : J ≠ ⊤ := by
    intro htop
    apply hnd
    have h1 : (1 : 𝓞 E) ∈ J := htop ▸ Submodule.mem_top
    simpa using (hJ 1).1 h1
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJtop
  have hgJ : g ∈ J := (hJ g).2 (dvd_mul_right g c)
  have hMbot : M ≠ ⊥ := by
    intro hb
    have hgM := hJM hgJ
    rw [hb, Ideal.mem_bot] at hgM
    exact hg hgM
  obtain ⟨s, hsP, hs⟩ := h ⟨M, hM.isPrime, hMbot⟩ (hJM hgJ)
  exact hsP (hJM ((hJ s).2 hs))
