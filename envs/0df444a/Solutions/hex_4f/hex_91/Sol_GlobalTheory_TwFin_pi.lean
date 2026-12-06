-- Prove2me | solution 1 for GlobalTheory.TwFin.pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:55.378614+00:00
-- url     : https://prove2.me/submissions/c91492ad-59b1-4450-8a61-64b4bf334e28

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1UnramifiedStatement
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNormStatement
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFin
namespace GlobalTheory.TwFin
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)] (θ : ∀ i, H i →* H i)
    (K : ∀ i, Subgroup (H i)) (δ N : ∀ i, H i) (h : ∀ i, TwFin (θ i) (K i) (δ i) (N i)) :
    TwFin (Pi.monoidHom fun i => (θ i).comp (Pi.evalMonoidHom H i)) (Subgroup.pi Set.univ K) δ N := by
  intro E
  have h' := fun i => h i (E.image fun x => x i)
  choose D hD using h'
  refine ⟨Fintype.piFinset D, fun t ht ⟨e, he, k, hk, hte⟩ => ?_⟩
  have hi : ∀ i, ∃ u ∈ GlobalTheory.BCT.twCent (θ i) (δ i), ∃ d ∈ D i, ∃ k ∈ K i, t i = u * d * k := fun i =>
    hD i (t i) (congrFun ht i) ⟨e i, Finset.mem_image_of_mem _ he, k i, hk i (Set.mem_univ i), congrFun hte i⟩
  choose u hu d hd k' hk' e' using hi
  refine ⟨u, ?_, d, Fintype.mem_piFinset.2 hd, k', fun i _ => hk' i, funext e'⟩
  funext i
  exact hu i
end GlobalTheory.TwFin
