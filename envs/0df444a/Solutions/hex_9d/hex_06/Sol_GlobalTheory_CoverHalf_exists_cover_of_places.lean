-- Prove2me | solution 1 for GlobalTheory.CoverHalf.exists_cover_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:40:26.505339+00:00
-- url     : https://prove2.me/submissions/cf45599a-02f0-43b6-b742-eaea99277631

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Theorems.hex_79.hex_73.Thm_GlobalTheory_CoverHalf_eq_prod_of_squarefree
import Theorems.hex_45.hex_8a.Thm_GlobalTheory_CoverHalf_squarefree_span_g
import Theorems.hex_73.hex_03.Thm_GlobalTheory_CoverHalf_not_mem_of_over_g
import Theorems.hex_96.hex_97.Thm_GlobalTheory_CoverHalf_coverHalf_le
import Theorems.hex_ff.hex_2d.Thm_GlobalTheory_CoverHalf_exists_coverLevel
import Theorems.hex_9f.hex_d4.Thm_GlobalTheory_CoverHalf_coverHalf_spec
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b1.hex_c6.Thm_Formalism_HC_HostRaw_two_dvd_QS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.CoverHalf
theorem _root_.solution (Q : Par D) (R : RealDat D A Ks) (hH : Q.PinHost) (hl : Q.PinLevel)
    (hP : ∀ PP, PP ∈ R.Pg ↔ Q.l.Mb ≤ PP.asIdeal) (hG : QGuard R) (t : T0) (hQ : IsTwistPlaces D.host.g (R.Q t)) :
    ∃ (pd : ℕ) (l₂ : Level Q.H), IsCoverLevel Q.l pd (coverHalf D (R.Q t)) l₂ ∧
      HalfIs R t Q.l.Mb (coverHalf D (R.Q t)) := by
  have hw : Q.H.w0 = w0E D := by
    have h1 := Q.H.two_weight_eq_one_add_root
    have h3 : Q.H.rt = rtE D := RingOfIntegers.ext hH.2.1
    rw [h3, ← two_w0E D] at h1
    exact mul_left_cancel₀ two_ne_zero h1
  have hb : (Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = bH D :=
    RingHom.ext fun a => RingOfIntegers.ext (Q.H.bar_eq a)
  have h2 : ∀ PP ∈ R.Q t, (2 : 𝓞 D.host.E) ∉ PP.asIdeal := fun PP hPP h => hG.2 t PP hPP (by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    obtain ⟨c, hc⟩ := D.host.two_dvd_QS
    refine Ideal.mul_mem_right _ _ ?_
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (by exact_mod_cast h))
  obtain ⟨pd, hodd, hc, hK, hp, hI⟩ := coverHalf_spec hQ h2 (hG.1 t)
  obtain ⟨l₂, hl₂⟩ := exists_coverLevel Q.l hl.2 pd _ hodd (by rw [hl.1]; exact hc) (by rw [hw]; exact hK)
    (by rw [hb]; exact hp) (by rw [hb]; exact hI)
  have hprod := Q.l.prod
  rw [hl.1] at hprod
  refine ⟨pd, l₂, hl₂, eq_prod_of_squarefree ?_ _ hP, fun PP h => coverHalf_le h, fun PP h => ?_⟩
  · exact (hprod ▸ squarefree_span_g D : Squarefree (Q.l.Mb * _)).of_mul_left
  · rcases h with h | h
    · refine not_mem_of_over_g PP ((hP PP).1 h (?_ : _ ∈ Q.l.Mb))
      rw [← Ideal.span_singleton_le_iff_mem, ← hprod]
      exact Ideal.mul_le_left
    · exact hG.2 t PP h
end GlobalTheory.CoverHalf
