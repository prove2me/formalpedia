-- Prove2me | solution 2 for GlobalTheory.OrdDetConj.ordDet_conj_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:51.637053+00:00
-- url     : https://prove2.me/submissions/b33a9506-0d16-45d0-b091-1fce298597b0

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_OrdDetConj_ordDet_conjP
import Theorems.hex_10.hex_bb.Thm_GlobalTheory_OrdDetConj_finite_pos
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.OrdDetConj
open GlobalTheory.CharValCompare
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.OrdDetConj
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) (N : Submodule (𝓞 E) (Sp E n)), IsSdLat N → (∀ P : HeightOneSpectrum (𝓞 E), ordDet (conjPrime₂ P) N = -ordDet P N) ∧ {Q : HeightOneSpectrum (𝓞 E) | ordDet Q N ≠ 0}.Finite := by
  intro E _ _ _ n N hN
  refine ⟨ordDet_conjP hN, ((finite_pos hN.1).union ((finite_pos hN.1).image conjPrime₂)).subset fun Q hQ => ?_⟩
  rcases lt_or_gt_of_ne hQ with h | h
  · refine Or.inr ⟨conjPrime₂ Q, ?_, conjP_conjP Q⟩
    rw [Set.mem_ofPred_eq, ordDet_conjP hN]
    exact neg_pos.2 h
  · exact Or.inl h
end GlobalTheory.OrdDetConj
