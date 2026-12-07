-- Prove2me | solution 1 for GlobalTheory.T.exists_frameStabilizerHaar_normalised_fibreMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:41:54.57023+00:00
-- url     : https://prove2.me/submissions/87de74cf-78f1-4f54-aaf1-0f06babb28eb

import Mathlib
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameStabilizerHaarNormalisedFibreMeasure
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameStabilizerHaarNormalisedFibreMeasureStatement
import Theorems.hex_db.hex_fe.Thm_GlobalTheory_LocalStabiliserTie_exists_tied_haar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → Formalism.MainNotions.UnusedSlot34.SWa1 F E σ n J → Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility F E σ n J → ∀ (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → Formalism.L2.SG.LocVol.IsStdChar ψ → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → 2 * (r + 1) < n → ∀ μG : Measure (HA (Fv F v) σ J), μG.IsHaarMeasure → ∃ μS : Measure (Ssub (Fv F v) σ J P), μS.IsHaarMeasure ∧ Formalism.L2.SG.LocVol.LocTieW σ J ψ v P μG μS := by
  first | exact @GlobalTheory.LocalStabiliserTie.exists_tied_haar | exact GlobalTheory.LocalStabiliserTie.exists_tied_haar | (intros; apply GlobalTheory.LocalStabiliserTie.exists_tied_haar <;> assumption)
end _root_.GlobalTheory.T
