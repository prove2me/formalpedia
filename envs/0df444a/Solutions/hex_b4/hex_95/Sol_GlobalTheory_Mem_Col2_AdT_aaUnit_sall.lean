-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.aaUnit_sall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:06.361982+00:00
-- url     : https://prove2.me/submissions/9bf6792e-ba7b-41b3-bfa1-97ce629ba8c5

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_98.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLatticeIdealTrivialAtChainBadPrimes
import Theorems.hex_c4.hex_47.Thm_GlobalTheory_Mem_Col2_AdT_inverseHalfDifferent_local_trivial_at_prime_norm
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_2b.hex_c1.Thm_GlobalTheory_Mem_Col2_Th_perAA_top
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_ThetaMove_BadPrimes_bad_primes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (u : B.Word) (a : I.ι) (χ : Submodule (𝓞 B.host.E) B.host.E → ℂ), (I.J.amb B χ).AAUnit (Sall (Pr := B.primes X) I.sel (I.tup a) u) := by
  intro B X I hOk u a χ P hP
  obtain ⟨hX, hPr, -⟩ := base_fields_primes_ok B X
  have bad := GlobalTheory.ThetaMove.BadPrimes.bad_primes B.fields (B.primes X) I.sel I.S (I.tup a) u hX hPr hOk.sel_ok
    (hOk.T_mem u) hOk.g_mem P hP
  show Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Th.perAA B.host ⊤) = _
  rw [Th.perAA_top]
  exact inverseHalfDifferent_local_trivial_at_prime_norm B.host P bad.2.1 bad.2.2.1
end GlobalTheory.Mem.Col2.AdT
