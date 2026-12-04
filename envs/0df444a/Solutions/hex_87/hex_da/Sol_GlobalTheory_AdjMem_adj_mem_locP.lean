-- Prove2me | solution 1 for GlobalTheory.AdjMem.adj_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:39:21.323748+00:00
-- url     : https://prove2.me/submissions/5a1aee29-9642-47a5-9411-d446127f9896

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
import Theorems.hex_65.hex_6d.Thm_GlobalTheory_AdjMem_hStd_adj
import Theorems.hex_44.hex_eb.Thm_GlobalTheory_AdjMem_apply_mem_locP
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_35.hex_c9.Thm_GlobalTheory_Survey_StandardDeterminantUnits_mem_at_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
  GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.AdjMem
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
namespace GlobalTheory.AdjMem
theorem _root_.solution {AA : Submodule (𝓞 E) E} {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)}
    {P : HeightOneSpectrum (𝓞 E)} (hN : IsSdLat N) (hN' : IsSdLat N')
    (hA : localization₂ (conjPrime₂ P).asIdeal AA = localization₂ (conjPrime₂ P).asIdeal (1 : Submodule (𝓞 E) E))
    {x : HomE E a b} (hx : x ∈ perO AA N N') {y : Sp E b} (hy : y ∈ localization₂ P.asIdeal N') : adj x y ∈ localization₂ P.asIdeal N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = conjPrime₂ Q := ⟨conjPrime₂ P, (GlobalTheory.CharValCompare.conjP_conjP P).symm⟩
  rw [GlobalTheory.CharValCompare.conjP_conjP] at hA
  rw [GlobalTheory.Survey.StandardDeterminantUnits.mem_at_conj hN'.1.fg hN'.2] at hy
  rw [GlobalTheory.Survey.StandardDeterminantUnits.mem_at_conj hN.1.fg hN.2]
  intro v hv
  rw [hStd_adj]
  exact hy _ (apply_mem_locP hA hx hv)
end GlobalTheory.AdjMem
