-- Prove2me | solution 1 for GlobalTheory.BasePrimes.absNorm_eq_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:27:51.874812+00:00
-- url     : https://prove2.me/submissions/db021056-4b4f-4dc7-8df6-7e7de16af56e

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Theorems.hex_25.hex_be.Thm_GlobalTheory_BasePrimes_prod_absNorm_divs_dvd
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_BasePrimes_le_absNorm_of_mem
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BasePrimes
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.BasePrimes
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h : (divs (p : 𝓞 E)).card = Module.finrank ℚ E)
    (P : HeightOneSpectrum (𝓞 E)) (hP : (p : 𝓞 E) ∈ P.asIdeal) : Ideal.absNorm P.asIdeal = p := by
  have hp0 : (p : 𝓞 E) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 := prod_absNorm_divs_dvd hp0
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, ← h] at h1
  have h2 := Nat.le_of_dvd (pow_pos hp.pos _) h1
  by_contra hne
  have hlt : p < Ideal.absNorm P.asIdeal := lt_of_le_of_ne (le_absNorm_of_mem hp P hP) (Ne.symm hne)
  have h3 : ∏ _Q ∈ divs (p : 𝓞 E), p < ∏ Q ∈ divs (p : 𝓞 E), Ideal.absNorm Q.asIdeal :=
    Finset.prod_lt_prod (fun _ _ => hp.pos) (fun Q hQ => le_absNorm_of_mem hp Q ((mem_divs hp0 Q).1 hQ))
      ⟨P, (mem_divs hp0 P).2 hP, hlt⟩
  rw [Finset.prod_const] at h3
  omega
end GlobalTheory.BasePrimes
