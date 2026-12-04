-- Prove2me | solution 1 for GlobalTheory.CoverHalf.half_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:01.144673+00:00
-- url     : https://prove2.me/submissions/17ce1ad4-938d-43b9-8d87-90dad2f31b1a

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le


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
theorem _root_.solution (Q : Par D) (hl : Q.PinLevel) {pb : Fin 2 → 𝓞 D.host.E} (hT : IsTypeDatum D.host.g pb)
    (hO : Oriented Q.l pb) : Q.l.Mb = Ideal.span {pb 0 * pb 1} := by
  set b := (Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) with hbdef
  have hn : ∀ i, pb i * b (pb i) = (D.host.g i : 𝓞 D.host.E) := fun i => by
    apply RingOfIntegers.ext
    have h1 := hT.norm i
    have h2 : ((b (pb i) : 𝓞 D.host.E) : D.host.E) = star (pb i : D.host.E) := Q.H.bar_eq (pb i)
    rw [← h2] at h1
    exact h1
  have hprod := Q.l.prod
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hO)
  have h1 : Ideal.span {pb 0 * pb 1} * (Ideal.span {pb 0 * pb 1}).map b = Ideal.span {(Q.l.M : 𝓞 D.host.E)} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton, map_mul, mul_mul_mul_comm, hn, hn, hl.1,
      Nat.cast_mul]
  rw [hC, Ideal.map_mul, mul_mul_mul_comm, hprod] at h1
  have h0 : Ideal.span {(Q.l.M : 𝓞 D.host.E)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    have := Q.l.three_le
    exact_mod_cast (by omega : Q.l.M ≠ 0)
  have h2 : C * C.map b = 1 := mul_left_cancel₀ h0 (h1.trans (mul_one _).symm)
  have h3 : C = ⊤ := top_le_iff.1 (by rw [← Ideal.one_eq_top, ← h2]; exact Ideal.mul_le_left)
  rw [hC, h3, Ideal.mul_top]
end GlobalTheory.CoverHalf
