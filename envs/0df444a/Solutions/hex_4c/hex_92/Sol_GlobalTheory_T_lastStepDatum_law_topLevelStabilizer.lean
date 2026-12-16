-- Prove2me | solution 1 for GlobalTheory.T.lastStepDatum_law_topLevelStabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:55:55.713578+00:00
-- url     : https://prove2.me/submissions/6b179781-c657-493e-9670-746644e11066

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawTopLevelStabilizer
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_2c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawTopLevelStabilizerStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_82.hex_58.Thm_GlobalTheory_StabTopLaw_xiTop_stab_law
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ), X.Ok → Pr.Ok → IsSel X sel → (∀ i, Pr.g i ∈ S) → (∀ v, Pr.T v ∈ S) → L.Ok Ch sel mu cst G m2 → Ch.Ok → cst.sharp = true → R.m ≤ cst.A → (∀ j, j ≤ m2 + 1 → ∀ (b : L.β j) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → L.h j b P = 1) → 2 * cst.M ≤ twTopDepth R → ∀ (u : Pr.Word) (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (p' : ChPt (R := R) sel mu u (m2 + 1 + 1)) (a : FrmG (twLt Ch (m2 + 1 + 1)) (twTt (R := R) sel mu (m2 + 1 + 1))), Y ∈ ybSet sel mu cst p.deco.1.N → a • p' = p' → ∀ x, XiTop Ch sel mu cst (m2 + 1) p Y p' (a.1.1.toLinearMap ∘ₗ x) * ∏ P : rowSG Pr sel mu, muAt Ch sel mu cst (m2 + 1) P ((LinearEquiv.det a.1.1 : X.Eˣ) : X.E) = (((twLt Ch (m2 + 1 + 1)).chr a.2.1 * (twTt (R := R) sel mu (m2 + 1 + 1)).chr a.2.2 : X.Kˣ) : X.K) * XiTop Ch sel mu cst (m2 + 1) p Y p' x := by
  first | exact @GlobalTheory.StabTopLaw.xiTop_stab_law | exact GlobalTheory.StabTopLaw.xiTop_stab_law | (intros; apply GlobalTheory.StabTopLaw.xiTop_stab_law <;> assumption)
end _root_.GlobalTheory.T
