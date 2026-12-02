-- Prove2me | solution 1 for Formalism.L2.DIV.lc_dvd_of_sqfree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:16:37.389468+00:00
-- url     : https://prove2.me/submissions/b06d304c-5882-4023-a472-3a0d937d636c

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace Formalism.L2.DIV
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] (g b : R) (hg : g ≠ 0)
    (hsq : ∀ P : Ideal R, P.IsPrime → g ∈ P → g ∉ P ^ 2)
    (hb : ∀ P : Ideal R, P.IsPrime → g ∈ P → b ∈ P) : g ∣ b := by
  classical
  by_cases hb0 : b = 0
  · rw [hb0]; exact dvd_zero g
  have hI : Ideal.span {g} ≠ (0 : Ideal R) := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hg
  have hK : Ideal.span {b} ≠ (0 : Ideal R) := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hb0
  have hsqf : Squarefree (Ideal.span {g} : Ideal R) := by
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hI]
    intro P hP hd
    have hPp : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP)
    rw [← pow_two, Ideal.dvd_span_singleton] at hd
    exact hsq P hPp (Ideal.pow_le_self two_ne_zero hd) hd
  have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI).1 hsqf
  have hdvd : (Ideal.span {g} : Ideal R) ∣ Ideal.span {b} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hK,
      Multiset.le_iff_subset hnd]
    intro P hP
    rw [Ideal.mem_normalizedFactors_iff hI] at hP
    rw [Ideal.mem_normalizedFactors_iff hK]
    refine ⟨hP.1, ?_⟩
    rw [Ideal.span_singleton_le_iff_mem]
    exact hb P hP.1 (hP.2 (Ideal.mem_span_singleton_self g))
  rw [Ideal.dvd_span_singleton, Ideal.mem_span_singleton] at hdvd
  exact hdvd
end Formalism.L2.DIV
