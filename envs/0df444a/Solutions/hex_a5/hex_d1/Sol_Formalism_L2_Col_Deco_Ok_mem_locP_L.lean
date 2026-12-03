-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.mem_locP_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:13.444531+00:00
-- url     : https://prove2.me/submissions/7ce43cba-4196-4280-90f2-14f5e1064132

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L
import Theorems.hex_d8.hex_d7.Thm_Formalism_L2_Col_Deco_Ok_L_le_N
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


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
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (x : Sp E n) :
    x ∈ localization₂ P.1.asIdeal d.L ↔ x ∈ d.at P.1 ∧ d.f P x = 0 := by
  classical
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := (show ∃ s ∈ P.1.asIdeal.primeCompl, s • x ∈ d.L from hx)
    have hxN : x ∈ d.at P.1 :=
      show ∃ s ∈ P.1.asIdeal.primeCompl, s • x ∈ d.N from ⟨s, hs, hd.L_le_N hsx⟩
    refine ⟨hxN, ?_⟩
    have h0 : d.f P (s • x) = 0 := ((hd.mem_L _).mp hsx).2 P
    rw [hd.f_smul P s x hxN] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (fun h => Ideal.mem_primeCompl_iff.mp hs (Ideal.Quotient.eq_zero_iff_mem.mp h))
  · rintro ⟨hxN, hfx⟩
    obtain ⟨s, hs, hsx⟩ := (show ∃ s ∈ P.1.asIdeal.primeCompl, s • x ∈ d.N from hxN)
    have hu : ∀ Q : ST, ∃ s : 𝓞 E, (Q ≠ P → s ∈ Q.1.asIdeal) ∧ s ∉ P.1.asIdeal := by
      intro Q
      by_cases hQ : Q = P
      · exact ⟨1, fun h => absurd hQ h, fun h1 => P.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)⟩
      · obtain ⟨s, hs1, hs2⟩ := exists_mem_notMem (P := Q.1) (Q := P.1) (fun h => hQ (Subtype.ext h))
        exact ⟨s, fun _ => hs1, hs2⟩
    choose u huQ huP using hu
    have htP : (∏ Q, u Q) ∉ P.1.asIdeal := by
      have hm : (∏ Q, u Q) ∈ P.1.asIdeal.primeCompl :=
        Submonoid.prod_mem _ fun Q _ => Ideal.mem_primeCompl_iff.mpr (huP Q)
      exact Ideal.mem_primeCompl_iff.mp hm
    have htQ : ∀ Q : ST, Q ≠ P → (∏ Q', u Q') ∈ Q.1.asIdeal := fun Q hQ => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ Q)]
      exact Ideal.mul_mem_right _ _ (huQ Q hQ)
    show ∃ s ∈ P.1.asIdeal.primeCompl, s • x ∈ d.L
    refine ⟨(∏ Q, u Q) * s, P.1.asIdeal.primeCompl.mul_mem (Ideal.mem_primeCompl_iff.mpr htP) hs, ?_⟩
    rw [mul_smul]
    refine (hd.mem_L _).mpr ⟨Submodule.smul_mem _ _ hsx, fun Q => ?_⟩
    rw [hd.f_smul Q _ _ (mem_localized_of_mem _ _ hsx)]
    by_cases hQ : Q = P
    · subst hQ
      rw [hd.f_smul Q s x hxN, hfx, mul_zero, mul_zero]
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (htQ Q hQ), zero_mul]
end Deco.Ok
end Formalism.L2.Col
