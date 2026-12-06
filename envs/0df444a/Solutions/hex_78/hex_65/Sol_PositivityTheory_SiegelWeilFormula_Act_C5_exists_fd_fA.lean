-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.exists_fd_fA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:29.887592+00:00
-- url     : https://prove2.me/submissions/7995c09f-3708-452e-93df-9783d4e6b863

import Definitions.hex_61.hex_c0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EisensteinNormSumRationalInvariant
import Definitions.hex_4f.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IsFirstChernFamily
import Definitions.hex_54.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_AddFDOfCover
import Definitions.hex_35.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_InclRSmul
import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_3a.hex_c1.Thm_GlobalTheory_AdeleDiscrete_exists_nhds_zero_principal_eq_zero
import Theorems.hex_de.hex_cc.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_addFD_of_cover__fd331cf4c433


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (R : RD d) (L : LD d)
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution : ∃ 𝓐 : Set (AF F), IsAddFundamentalDomain (fA F) 𝓐 (lamA F) ∧ lamA F 𝓐 ≠ 0 ∧ lamA F 𝓐 ≠ ⊤ := by
  haveI : DiscreteTopology (fA F) := by
    obtain ⟨U, hU, hU0⟩ := GlobalTheory.AdeleDiscrete.exists_nhds_zero_principal_eq_zero F
    obtain ⟨O, hOU, hO, h0⟩ := mem_nhds_iff.1 hU
    refine discreteTopology_of_isOpen_singleton_zero ?_
    convert hO.preimage continuous_subtype_val using 1
    ext ⟨x, hx⟩
    constructor
    · intro h
      have h1 : x = 0 := congrArg Subtype.val (Set.mem_singleton_iff.1 h)
      subst h1
      exact h0
    · intro h
      obtain ⟨y, rfl⟩ := hx
      have hy : y = 0 := hU0 y (hOU h)
      subst hy
      exact Set.mem_singleton_iff.2 (Subtype.ext (map_zero _))
  obtain ⟨K, hK, hKx⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele F
  obtain ⟨𝓐, h𝓐, hc⟩ := ComplexParameterFamilyContinuity.addFD_of_cover' (fA F) hK (fun x => by
    obtain ⟨y, hy⟩ := hKx x
    exact ⟨-algebraMap F (AF F) y, ⟨-y, map_neg _ _⟩, by rwa [neg_add_eq_sub]⟩) (lamA F)
  refine ⟨𝓐, h𝓐, h𝓐.measure_ne_zero (NeZero.ne _), ?_⟩
  exact ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono subset_closure)
end PositivityTheory.SiegelWeilFormula.Act.C5
