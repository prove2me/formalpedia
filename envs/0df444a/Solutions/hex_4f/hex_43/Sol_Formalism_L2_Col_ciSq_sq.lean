-- Prove2me | solution 1 for Formalism.L2.Col.ciSq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:49.2585+00:00
-- url     : https://prove2.me/submissions/8658082a-5bb9-4da7-b6f7-4cc97e39ba99

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_00.hex_de.Thm_Formalism_L2_Col_ciFinite
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
variable {Ch}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (hCh : Ch.Ok) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vGs) (h4 : qOf P % 4 = 1) :
    ciSq Ch P ^ 2 = (qOf P : X.K) := by
  classical
  have hqp := ciQOf_prime hPr hP
  have hfin : Finite (𝓞 X.E ⧸ P.asIdeal) := ciFinite hqp.ne_zero
  unfold ciSq
  rw [dif_pos ⟨hP, hfin⟩]
  let _ : Fintype (𝓞 X.E ⧸ P.asIdeal) := Fintype.ofFinite _
  let _ := Ideal.Quotient.field P.asIdeal
  have hcard : Fintype.card (𝓞 X.E ⧸ P.asIdeal) = qOf P := by rw [← Nat.card_eq_fintype_card, ciCard]
  have hq0 : ((qOf P : ℕ) : 𝓞 X.E ⧸ P.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (ciQ_mem P)
  have hch : ringChar (𝓞 X.E ⧸ P.asIdeal) = qOf P := by
    have h1 := ringChar.dvd hq0
    rcases (Nat.dvd_prime hqp).1 h1 with h2 | h2
    · exact absurd h2 (CharP.ringChar_ne_one)
    · exact h2
  have hq2 : ringChar (𝓞 X.E ⧸ P.asIdeal) ≠ 2 := by rw [hch]; omega
  have hχ₁ : (quadraticChar (𝓞 X.E ⧸ P.asIdeal)).ringHomComp (Int.castRingHom X.K) ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hq2
    refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
    show ((quadraticChar (𝓞 X.E ⧸ P.asIdeal) a : ℤ) : X.K) ≠ 1
    rw [ha]; norm_num
  have hχ₂ : ((quadraticChar (𝓞 X.E ⧸ P.asIdeal)).ringHomComp (Int.castRingHom X.K)).IsQuadratic :=
    MulChar.IsQuadratic.comp (quadraticChar_isQuadratic _) _
  have hψ : (Ch.psi0 ⟨P, hP⟩).IsPrimitive := AddChar.IsPrimitive.of_ne_one (hCh.psi_zero_nontrivial_character _)
  have h := gaussSum_sq hχ₁ hχ₂ hψ
  have key : ((quadraticChar (𝓞 X.E ⧸ P.asIdeal)).ringHomComp (Int.castRingHom X.K)) (-1) *
      ((Fintype.card (𝓞 X.E ⧸ P.asIdeal) : ℕ) : X.K) = (qOf P : X.K) := by
    show ((quadraticChar (𝓞 X.E ⧸ P.asIdeal) (-1) : ℤ) : X.K) * _ = _
    rw [quadraticChar_neg_one hq2, hcard, ZMod.χ₄_nat_one_mod_four h4]
    push_cast; ring
  convert h.trans key using 3
end Formalism.L2.Col
