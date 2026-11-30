-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.h_samesing_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:21:54.642791+00:00
-- url     : https://prove2.me/submissions/80816519-4baa-4bd9-8a01-c2f12664fe25

import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_86.hex_05.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HSamesing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (P : Ideal (MRing ι))
    (hP : P.IsPrime) (f g : MRing ι) (hu : UnitRatio P f g) (z : (Σ k, ι k) → ℂ) (hz : z ∈ mcPts P)
    (u v : MRing ι) (huv : u * f - v * g ∈ P) (hu0 : evC z u ≠ 0) : evC z v ≠ 0 := by
  intro hv0
  obtain ⟨hf, -, hW⟩ := hu
  let φ : MRing ι →+* ℂ := (MvPolynomial.eval z).comp (MvPolynomial.map (Int.castRingHom ℂ))
  have hφ : ∀ h, φ h = evC z h := fun h => rfl
  have hWp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hPW : P ≤ RingHom.ker φ := fun h hh => (RingHom.mem_ker).2 (by rw [hφ]; exact hz.2 h hh)
  have hrel : IsRelevant (RingHom.ker φ) := by
    intro k
    obtain ⟨i, hi⟩ := hz.1 k
    refine ⟨i, fun h => hi ?_⟩
    have := (RingHom.mem_ker).1 h
    simpa [φ] using this
  obtain ⟨u', v', -, hv', h'⟩ := hW _ hWp hPW hrel
  have hmem : (u * v' - v * u') * f ∈ P := by
    have e : (u * v' - v * u') * f = v' * (u * f - v * g) - v * (u' * f - v' * g) := by ring
    rw [e]
    exact P.sub_mem (P.mul_mem_left _ huv) (P.mul_mem_left _ h')
  have hin : u * v' - v * u' ∈ P := (hP.mem_or_mem hmem).resolve_right hf
  have h0 : φ (u * v' - v * u') = 0 := by rw [hφ]; exact hz.2 _ hin
  rw [map_sub, map_mul, map_mul, hφ v, hv0, zero_mul, sub_zero] at h0
  have hv'' : φ v' ≠ 0 := fun h => hv' (RingHom.mem_ker.2 h)
  exact mul_ne_zero (by rw [hφ]; exact hu0) hv'' h0
end PositivityTheory.UnitarySelfGeneration
