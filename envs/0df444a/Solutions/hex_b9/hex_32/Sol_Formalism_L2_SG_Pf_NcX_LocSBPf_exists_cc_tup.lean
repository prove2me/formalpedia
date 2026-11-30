-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.LocSBPf.exists_cc_tup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:58:26.763683+00:00
-- url     : https://prove2.me/submissions/84f2a52f-4190-42a1-85ef-0dbbd15909fd

import Mathlib
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Definitions.hex_35.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmA
import Definitions.hex_14.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmC
import Definitions.hex_50.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensFibV
import Definitions.hex_6b.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoGram
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_3e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensPos
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXLocSB
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_bd.hex_46.Thm_PI_VolStabW_DeterminantAdmissible_isClopen_translate
import Theorems.hex_2c.hex_b8.Thm_PI_VolStabW_DeterminantAdmissible_isCompact_translate
import Theorems.hex_64.hex_c0.Thm_PI_VolStabW_DeterminantAdmissible_mem_translate
import Theorems.hex_93.hex_1c.Thm_PI_VolStabW_locallyCompact_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LocSBPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcX.FinVolSk Formalism.L2.SG.Pf.NcX.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable [FiniteDimensional F E]
namespace Formalism.L2.SG.Pf.NcX.LocSBPf
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {a : ℕ} {O : Set (Fin a → Fin n → Fv F v ⊗[F] E)}
    (hO : IsOpen O) {y : Fin a → Fin n → Fv F v ⊗[F] E} (hy : y ∈ O) :
    ∃ W, IsClopen W ∧ IsCompact W ∧ y ∈ W ∧ W ⊆ O := by
  classical
  let b := Module.finBasis F E
  have : LocallyCompactSpace (Fv F v) := PI.VolStabW.locallyCompact_Fv F v
  let h := PI.VolStabW.DeterminantAdmissible.crdH (a := a) (M := n) b (Fv F v)
  obtain ⟨V, hV, hpV, hVO⟩ :=
    (loc_compact_Haus_tot_disc_of_zero_dim (H := Fin a × Fin n × Fin (Module.finrank F E) → Fv F v)).exists_subset_of_mem_open
      (Set.mem_image_of_mem h hy) (h.isOpenMap O hO)
  let K : Set (Fin a × Fin n × Fin (Module.finrank F E) → Fv F v) :=
    Set.pi Set.univ fun c => (Homeomorph.subRight (h y c)) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v))
  have hKo : IsClopen K :=
    ⟨isClosed_set_pi fun c _ => (PI.VolStabW.DeterminantAdmissible.isClopen_translate v (h y c)).isClosed,
      isOpen_set_pi Set.finite_univ fun c _ => (PI.VolStabW.DeterminantAdmissible.isClopen_translate v (h y c)).isOpen⟩
  have hKc : IsCompact K := isCompact_univ_pi fun c => PI.VolStabW.DeterminantAdmissible.isCompact_translate v (h y c)
  have hpK : h y ∈ K := fun c _ => PI.VolStabW.DeterminantAdmissible.mem_translate v (h y c)
  refine ⟨h ⁻¹' (V ∩ K), (hV.inter hKo).preimage h.continuous,
    h.isCompact_preimage.2 (hKc.of_isClosed_subset (hV.inter hKo).isClosed Set.inter_subset_right),
    ⟨hpV, hpK⟩, fun z hz => ?_⟩
  obtain ⟨z', hz', hzz⟩ := hVO hz.1
  rw [← h.injective hzz]
  exact hz'
end Formalism.L2.SG.Pf.NcX.LocSBPf
