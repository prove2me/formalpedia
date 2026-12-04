-- Prove2me | solution 1 for GlobalTheory.UnfoldTwoSided.degOne_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:31:33.681149+00:00
-- url     : https://prove2.me/submissions/b4263f7b-3b86-4680-8c8a-8e3e583a70d2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Proof_NormalFormAtPrime_twistDegOne_of_isSel
import Theorems.hex_d1.hex_9a.Thm_GlobalTheory_TypePrimeUnif_typePrime_mem_and_notMem_sq
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.UnfoldTwoSided
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (P : rowSG Pr sel mu) : IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P.1 := by
  by_cases hP : P.1 ∈ Pr.vGs
  · obtain ⟨i, hi⟩ : ∃ i, P.1 ∈ Pr.vG i := (Finset.mem_union.mp hP).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
    have hq : qOf P.1 = Pr.g i := hPr.vG_norm i _ hi
    have := (GlobalTheory.TypePrimeUnif.typePrime_mem_and_notMem_sq hX hPr i P.1 hi).2
    exact ⟨hq ▸ hPr.g_prime i, hq ▸ this⟩
  · exact Proof.NormalFormAtPrime.twistDegOne_of_isSel sel mu hX.rankE hsel P hP
end GlobalTheory.UnfoldTwoSided
