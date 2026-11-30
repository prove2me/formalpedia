-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.decEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:34:22.444452+00:00
-- url     : https://prove2.me/submissions/451428c6-db15-49af-81f3-cd36dc97d6d6

import Definitions.hex_cf.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFacts
import Definitions.hex_19.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineComparison
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Polynomial CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
section Factor
variable {R : Type} [CommRing R] {e : R}
local notation "Q" e:max => Ideal.Quotient.mk (Ideal.span {1 - e})
private theorem aic_quot (I : Ideal R) (h : ∀ P : R[X], P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x) :
    ∀ P : (R ⧸ I)[X], P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x := by
  intro P hP hd
  have hl : P ∈ Polynomial.lifts (Ideal.Quotient.mk I) :=
    (Polynomial.mem_lifts _).2 (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective P)
  obtain ⟨q, rfl, hdeg, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hP
  obtain ⟨x, hx⟩ := h q hq (hdeg ▸ hd)
  exact ⟨_, hx.map⟩
private theorem val_quot (he : IsIdempotentElem e) {π : R}
    (h : ∀ f g : R, (∃ N : ℕ, π ^ N ∈ Ideal.span {f, g}) →
      ∃ u : R, IsIdempotentElem u ∧ u * f ∈ Ideal.span {g} ∧ (1 - u) * g ∈ Ideal.span {f}) :
    ∀ f g : R ⧸ Ideal.span {1 - e}, (∃ N : ℕ, (Q e) π ^ N ∈ Ideal.span {f, g}) →
      ∃ u : R ⧸ Ideal.span {1 - e}, IsIdempotentElem u ∧ u * f ∈ Ideal.span {g} ∧ (1 - u) * g ∈ Ideal.span {f} := by
  intro f g ⟨N, hN⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective g
  obtain ⟨c', d', hcd⟩ := Ideal.mem_span_pair.1 hN
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
  have hE : e * (c * a + d * b) = e * π ^ N := by
    rw [← mk_eq_iff he]
    simpa only [map_add, map_mul, map_pow] using hcd
  obtain ⟨u, hu, h1, h2⟩ := h (a * e + (1 - e)) (b * e) ⟨N, Ideal.mem_span_pair.2
    ⟨c * e + π ^ N * (1 - e), d, by
      linear_combination hE + (c * a - c - π ^ N * a + π ^ N) * he.eq⟩⟩
  have hm : (Q e) (1 - e) = 0 := by rw [map_sub, map_one, mk_self he, sub_self]
  have ha : (Q e) (a * e + (1 - e)) = (Q e) a := by
    rw [map_add, map_mul, mk_self he, hm, mul_one, add_zero]
  have hb : (Q e) (b * e) = (Q e) b := by rw [map_mul, mk_self he, mul_one]
  rw [Ideal.mem_span_singleton] at h1 h2
  refine ⟨(Q e) u, ?_, ?_, ?_⟩
  · show (Q e) u * (Q e) u = (Q e) u
    rw [← map_mul, hu.eq]
  · rw [Ideal.mem_span_singleton]
    have := map_dvd (Q e) h1
    rwa [hb, map_mul, ha] at this
  · rw [Ideal.mem_span_singleton]
    have := map_dvd (Q e) h2
    rwa [ha, map_mul, hb, map_sub, map_one] at this
end Factor
variable {l : ℕ} [Fact l.Prime]
private theorem factor_isTest (A : PAlg l) {e : A.A} (he : IsIdempotentElem e) (h : A.IsTest) :
    (factor A he).IsTest :=
  ⟨aic_quot _ h.1, val_quot he h.2⟩
end UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Polynomial CrystallineSemistableComparison
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution : DecEx := by
  intro l _ A ι _ e he
  refine ⟨fun i => ⟨factor A.obj (he.idem i), factor_isTest _ _ A.property⟩,
    fun i => ObjectProperty.homMk ⟨Ideal.Quotient.mk _, rfl⟩, ?_, fun i => ?_⟩
  · exact he.bijective_pi
  · exact mk_self (he.idem i)
end UpperTheory.Ru.crystallineComparison
