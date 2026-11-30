-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:12:12.290297+00:00
-- url     : https://prove2.me/submissions/a8fe04fd-ccef-4201-a73c-2cf24d7579c2

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_52.hex_e6.Thm_GlobalTheory_Mass_Hyperplane_cj_cj
import Theorems.hex_ff.hex_ab.Thm_GlobalTheory_Mass_Hyperplane_conjIdeal_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution {P : Ideal (𝓞 K)} (hP : P.IsMaximal) (hc : conjIdeal (K := K) P ≠ P) :
    ∃ e ∈ P, 1 - cj K e ∈ P := by
  rw [conjIdeal_eq] at hc
  have hm : (P.comap (cj K)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ fun s => ⟨cj K s, cj_cj s⟩
  have := hP.coprime_of_ne hm hc.symm
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 (this ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ P ⊔ P.comap (cj K))
  refine ⟨e, he, ?_⟩
  have : 1 - cj K e = cj K f := by rw [← map_one (cj K), ← hef, map_add]; ring
  rw [this]
  exact hf
end GlobalTheory.Mass.Hyperplane
