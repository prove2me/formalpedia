-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.exists_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:58:30.681544+00:00
-- url     : https://prove2.me/submissions/14a7e630-da59-43d4-8150-e947bc3ec604

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {t : Ω}
    (ht : t ∈ integralClosure (chartRingZ y c) Ω) :
    ∃ Q : Polynomial (MRing ι), Q.Monic ∧
      Q.eval₂ (aeval (chartVec y c) : MRing ι →ₐ[ℤ] Ω).toRingHom t = 0 := by
  obtain ⟨p, hp, hpt⟩ := ht
  have hv : chartVec y c = fun q : Σ k, ι k => y q / y ⟨q.1, c q.1⟩ := by
    funext q
    simp [chartVec, div_eq_mul_inv]
  let π : MRing ι →ₐ[ℤ] chartRingZ y c :=
    aeval fun q => ⟨chartVec y c q, Algebra.subset_adjoin ⟨q, by rw [hv]⟩⟩
  have hπ : ∀ f, ((π f : chartRingZ y c) : Ω) = aeval (chartVec y c) f := by
    intro f
    have : (chartRingZ y c).val.comp π = aeval (chartVec y c) := by
      apply MvPolynomial.algHom_ext
      intro q
      simp [π]
    rw [← this]
    rfl
  have hs : Function.Surjective π.toRingHom := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ (aeval (chartVec y c) : MRing ι →ₐ[ℤ] Ω).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hv]
      exact hx
    obtain ⟨f, hf⟩ := hx'
    exact ⟨f, Subtype.ext ((hπ f).trans hf)⟩
  obtain ⟨Q, hmap, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ hs p)) hp
  refine ⟨Q, hQ, ?_⟩
  rw [← hmap, Polynomial.eval₂_map] at hpt
  have hc : (algebraMap (chartRingZ y c) Ω).comp π.toRingHom =
      (aeval (chartVec y c) : MRing ι →ₐ[ℤ] Ω).toRingHom := RingHom.ext hπ
  rwa [hc] at hpt
end GlobalTheory.CompanionTheory.Ar.ArchBd
