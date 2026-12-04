-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.BddG.omPhi_bdd_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:01.117092+00:00
-- url     : https://prove2.me/submissions/2a143459-cdc0-4281-bc17-3eaa0f85837c

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingIsGoodCyclotomicInvariantReferenceLatti
import Definitions.hex_d0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrime
import Theorems.hex_85.hex_be.Thm_GlobalTheory_Mem_Col2_BddG_homBdd_of_good
import Theorems.hex_34.hex_9d.Thm_GlobalTheory_Mem_Col2_BddG_good_omPhi_two
import Theorems.hex_6d.hex_db.Thm_GlobalTheory_ColPeriod_chArg_int
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_Mem_LevFin_intAt_neg
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BddG
open GlobalTheory.LastSteps GlobalTheory.ColPeriod
namespace GlobalTheory.Mem.Col2.BddG
theorem _root_.solution {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
    (cst : LocCst X (rowSG Pr sel mu)) (i : ℕ) (P : rowSG Pr sel mu) (hi : i + 2 ≤ R.m) (hP : P.1 ∈ Pr.vGs)
    (hal : AutY X R i) (h : AutY X R (i + 1)) (ha : hal ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1))
    (hb : h ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) (i + 1) P.1)) :
    HomBdd P.1 R.m (omPhi Ch sel mu cst i P hal h) ∧
      ∀ x, omPhi Ch sel mu cst i P hal h x ≠ 0 → IntAt P.1 ((qOf P.1 : X.E) * Loc.chArg x) := by
  have hg := good_omPhi_two Ch sel mu cst i P hi hP ha hb
  refine ⟨homBdd_of_good (by unfold cOf; omega) (by unfold cOf; omega) hg, fun x hx => ?_⟩
  have := GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_neg (chArg_int (hg.1 x hx))
  rwa [mul_neg, neg_neg] at this
end GlobalTheory.Mem.Col2.BddG
