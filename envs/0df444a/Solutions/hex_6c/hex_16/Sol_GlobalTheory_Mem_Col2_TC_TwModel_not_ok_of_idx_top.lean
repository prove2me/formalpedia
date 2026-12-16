-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.TwModel.not_ok_of_idx_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:01:00.357904+00:00
-- url     : https://prove2.me/submissions/f9e80def-9d46-471d-acd3-47c0c19c8203

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Theorems.hex_43.hex_4b.Thm_GlobalTheory_Mem_Col2_TC_TwModel_not_ok_G
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.TwModel
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.L2.Col _root_.Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (G : ChGlob X R.m) (m2 : ℕ)
namespace GlobalTheory.Mem.Col2.TC.TwModel
theorem _root_.solution {B : Base} {Y : PreX B.toPre} (I : TC B Y) {a : I.ι}
    (ht : I.idx a = twIdxTop I.Ch I.sel (I.tup a) (I.cst a) (B.R.m - 2) (twLt I.Ch) (twTt I.sel (I.tup a))) : ¬ I.Ok := by
  intro h
  have hP := (GlobalTheory.BasePrimes.primes_ok B Y).1
  have hc : 0 < ((B.primes Y).vG 0).card := by
    rw [hP.vG_card, B.fields_f]
    unfold Ranks.f Ranks.n
    positivity
  obtain ⟨w, hw⟩ := Finset.card_pos.1 hc
  have hw' : w ∈ (B.primes Y).vGs := by
    classical
    unfold Primes.vGs
    convert Finset.mem_union_left _ hw
  have h1 := h.idx_ok a
  rw [ht] at h1
  exact not_ok_G _ _ _ _ _ _ _ (h.sharp a) hw' h1
end GlobalTheory.Mem.Col2.TC.TwModel
