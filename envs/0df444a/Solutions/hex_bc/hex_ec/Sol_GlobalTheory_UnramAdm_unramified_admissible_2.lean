-- Prove2me | solution 2 for GlobalTheory.UnramAdm.unramified_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:53:56.392739+00:00
-- url     : https://prove2.me/submissions/bfc9e073-19f3-441b-a39d-a0970307e4be

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_e8.hex_ac.Thm_GlobalTheory_UnramAdm_unr_subset
import Theorems.hex_38.hex_3b.Thm_GlobalTheory_UnramAdm_continuous_padicInt
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_AdmClasses_not_isUnit_integers
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_3e.hex_9f.Thm_GlobalTheory_UnramGen_exists_gen_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
namespace GlobalTheory.UnramAdm
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P),
    S.CrysCalc → S.Closed → S.StdAdm → S.Lem0 (S.Γ.Wchi 1) → S.UnrAdm := by
  intro l _ P S hX hC hA _ X _ _ _
  obtain ⟨⟨⟨hO, hD, hFr⟩, -, -, hR, -⟩, hfin⟩ := GlobalTheory.LocalIntegers.good_integers l S.LL
  exact unr_subset (P.PD S.K) S.emb S.Γ hR hO hD hFr inferInstance (GlobalTheory.AdmClasses.not_isUnit_integers l S.LL) hfin
    (continuous_padicInt S.LL) (IK S.K) (GlobalTheory.UnramGen.exists_gen_degree S.K) S.D S.hyp.1.2.2.2.2.2 S.hyp.2.1 hX.1 hX.2.1 hX.2.2.1
    hX.2.2.2 ⟨fun f hf => ((hC _ _ _ _).1 f hf).1, fun f hf => ((hC _ _ _ _).1 f hf).2, (hC _ _ _ _).2⟩ X
    (hA.2 1 le_rfl S.D.one_le_letterBlockLength X)
end GlobalTheory.UnramAdm
