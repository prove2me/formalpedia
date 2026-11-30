-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.mem_span_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:33:15.440694+00:00
-- url     : https://prove2.me/submissions/90ec4c49-7371-4b0f-ab57-f87bd6ddf3fc

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_a8.hex_e6.Thm_DiscreteGroups_sglob_LConv_mem_span_delta_of_dense
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open GroundTheory.Automorphic.GLnLocal (congruenceSubgroup isOpen_congruenceSubgroup isCompact_congruenceSubgroup)
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (ψ : AddChar k Circle)
variable {ψ}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution {K : Subgroup (GL (Fin m) k)} (hKo : IsOpen (K : Set (GL (Fin m) k)))
    (hKc : IsCompact (K : Set (GL (Fin m) k))) (x : WT (m := m) ψ) (hx : ∀ κ ∈ K, rhoW ψ κ x = x) :
    x ∈ Submodule.span ℂ {y | ∃ g, Good ψ (K.map (MulAut.conj g).toMonoidHom) ∧
      y = rhoW ψ g⁻¹ (delta ψ (K.map (MulAut.conj g).toMonoidHom))} :=
  Submodule.span_mono (by rintro _ ⟨g, -, h⟩; exact ⟨g, h⟩) (mem_span_delta_of_dense hKo hKc dense_univ x hx)
end DiscreteGroups.sglob.LConv
