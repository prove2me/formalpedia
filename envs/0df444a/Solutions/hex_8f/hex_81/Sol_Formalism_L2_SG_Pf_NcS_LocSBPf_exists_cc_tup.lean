-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.LocSBPf.exists_cc_tup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:54.103852+00:00
-- url     : https://prove2.me/submissions/d06fc59e-3645-4c93-8649-d3ac5fde656d

import Mathlib
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_f7.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmC
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_01.hex_ce.Thm_PI_VolStabS_DeterminantAdmissible_isClopen_translate
import Theorems.hex_a1.hex_31.Thm_PI_VolStabS_DeterminantAdmissible_isCompact_translate
import Theorems.hex_58.hex_7a.Thm_PI_VolStabS_DeterminantAdmissible_mem_translate
import Theorems.hex_bb.hex_2e.Thm_PI_VolStabS_locallyCompact_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LocSBPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcS.FinVolSk Formalism.L2.SG.Pf.NcS.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable [FiniteDimensional F E]
namespace Formalism.L2.SG.Pf.NcS.LocSBPf
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {a : ℕ} {O : Set (Fin a → Fin n → Fv F v ⊗[F] E)}
    (hO : IsOpen O) {y : Fin a → Fin n → Fv F v ⊗[F] E} (hy : y ∈ O) :
    ∃ W, IsClopen W ∧ IsCompact W ∧ y ∈ W ∧ W ⊆ O := by
  classical
  let b := Module.finBasis F E
  have : LocallyCompactSpace (Fv F v) := PI.VolStabS.locallyCompact_Fv F v
  let h := PI.VolStabS.DeterminantAdmissible.crdH (a := a) (M := n) b (Fv F v)
  obtain ⟨V, hV, hpV, hVO⟩ :=
    (loc_compact_Haus_tot_disc_of_zero_dim (H := Fin a × Fin n × Fin (Module.finrank F E) → Fv F v)).exists_subset_of_mem_open
      (Set.mem_image_of_mem h hy) (h.isOpenMap O hO)
  let K : Set (Fin a × Fin n × Fin (Module.finrank F E) → Fv F v) :=
    Set.pi Set.univ fun c => (Homeomorph.subRight (h y c)) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v))
  have hKo : IsClopen K :=
    ⟨isClosed_set_pi fun c _ => (PI.VolStabS.DeterminantAdmissible.isClopen_translate v (h y c)).isClosed,
      isOpen_set_pi Set.finite_univ fun c _ => (PI.VolStabS.DeterminantAdmissible.isClopen_translate v (h y c)).isOpen⟩
  have hKc : IsCompact K := isCompact_univ_pi fun c => PI.VolStabS.DeterminantAdmissible.isCompact_translate v (h y c)
  have hpK : h y ∈ K := fun c _ => PI.VolStabS.DeterminantAdmissible.mem_translate v (h y c)
  refine ⟨h ⁻¹' (V ∩ K), (hV.inter hKo).preimage h.continuous,
    h.isCompact_preimage.2 (hKc.of_isClosed_subset (hV.inter hKo).isClosed Set.inter_subset_right),
    ⟨hpV, hpK⟩, fun z hz => ?_⟩
  obtain ⟨z', hz', hzz⟩ := hVO hz.1
  rw [← h.injective hzz]
  exact hz'
end Formalism.L2.SG.Pf.NcS.LocSBPf
