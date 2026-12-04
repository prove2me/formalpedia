-- Prove2me | solution 1 for GlobalTheory.TripleLocal.IsAttachedAll.hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:29:09.390969+00:00
-- url     : https://prove2.me/submissions/33b6ffa5-d422-4392-9490-624f11d92846

import Mathlib
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_5d.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TrivialOnInertiaOfUnr_d5f82434e8467b70
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Theorems.hex_63.hex_ed.Thm_GlobalTheory_PstLaws_unr_wdAt_iff
import Theorems.hex_8e.hex_2f.Thm_GlobalTheory_PstLaws_wdParameterAt_monodromy_zero_iff_potCrystalline
import Theorems.hex_44.hex_8a.Thm_GlobalTheory_Published_DeRhamPotSemistable_isPstAt
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleLocal
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.RowTie (WDTie)
open GlobalTheory.Pst GlobalTheory.GalOfCusp
variable (D : D7) (T : WDTie D.nd D.naut) {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {a : ℕ} (π : D.naut.CG a) (s : ℝ)
  (r : G D.host.E D.nd.Om →* GL (Fin a) (Qbar l))
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] {w : PlE D.host}
  (Bw : LocBridge l D.host.E D.nd.Om (Dec (F := D.host.E) (D.nd.plOm.1 w)) O)
variable {D T ι π s r}
namespace GlobalTheory.TripleLocal
namespace IsAttachedAll
theorem _root_.solution (hB : GlobalTheory.Published.DeRhamPotSemistable) (h : IsAttachedAll D T ι π s r) :
    IsAttachedHodge D T ι π s r := by
  refine ⟨h.toIsAttachedAway, fun w hw O _ _ _ Bw hj => ?_⟩
  obtain ⟨h1, h2⟩ := h.above w hw O Bw hj
  have hp := hB.isPstAt (D.locT l) Bw (resDec D.nd.plOm.1 r w) (h.cont.comp continuous_subtype_val) h1.deRham
  refine ⟨h1, fun hu => ?_, fun hm => ?_⟩
  · rw [← GlobalTheory.PstLaws.unr_wdAt_iff Bw (D.nd.plOm.2 w) hj (D.loc l) ι _ hp, h2, ← T.unr, D.naut.unr_tw]
    exact hu
  · rw [← GlobalTheory.PstLaws.wdParameterAt_monodromy_zero_iff_potCrystalline Bw (D.nd.plOm.2 w) hj (D.loc l) ι _ hp, h2, ← T.mono0, D.naut.monomial_twist_iff]
    exact hm
end IsAttachedAll
end GlobalTheory.TripleLocal
