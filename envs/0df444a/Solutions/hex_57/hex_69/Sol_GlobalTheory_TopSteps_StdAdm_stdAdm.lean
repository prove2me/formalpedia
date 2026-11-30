-- Prove2me | solution 1 for GlobalTheory.TopSteps.StdAdm.stdAdm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:16.226577+00:00
-- url     : https://prove2.me/submissions/ba940df9-3419-45db-a54f-69dd5591c909

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Theorems.hex_46.hex_b0.Thm_GlobalTheory_TopSteps_StdAdm_admissible_std
import Theorems.hex_ea.hex_3a.Thm_GlobalTheory_LocalIntegers_goodO_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
namespace GlobalTheory.TopSteps.StdAdm
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.CrysCalc → S.Closed → S.StdAdm := by
  intro l _ P S hcr hcl
  obtain ⟨⟨_, h1, h2⟩, -, -, h3, -⟩ := GlobalTheory.LocalIntegers.goodO_integers l S.LL
  exact admissible_std S.hyp.1.2.2.2.2.2 S.hyp.2.1 hcr.1 hcr.2.1 hcr.2.2.1
    (fun M M' _ _ _ _ π π' => ⟨fun f hf => ((hcl M M' π π').1 f hf).2, (hcl M M' π π').2⟩)
end GlobalTheory.TopSteps.StdAdm
