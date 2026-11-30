-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_nefOnF_map_red_6a656cbe839b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:06:29.448131+00:00
-- url     : https://prove2.me/submissions/617dd84b-3e8a-4e0b-8c41-d5798ca0888f

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
import Theorems.hex_8e.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_red_surjective_6a59d6b0919c
import Theorems.hex_f9.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ringKrullDim_red_4401860730b6
import Theorems.hex_65.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_isMultiHomogIdeal_comap_ce9431048c89

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hGeo : GeoNumStatement ι) {I : IFamily (ZMod ℓ) ι}
    (hI : IsFieldIntersection I) {P : Ideal (MRing ι)} {α : K → ℤ} (hN : NefOnFibres P α) :
    KH.NefOnF I (P.map (red ℓ)) α := by
  intro W' hW' hle
  obtain ⟨⟨hW'p, hW'h, hW'r⟩, hW'd⟩ := hW'
  set W := W'.comap (red ℓ) with hWdef
  have hmap : W.map (red ℓ) = W' := Ideal.map_comap_of_surjective _ (red_surjective ℓ) W'
  have hpW : ((ℓ : ℕ) : MRing ι) ∈ W := by
    have h0 : ((ℓ : ℕ) : MRingOver (ZMod ℓ) ι) = 0 := by
      rw [← map_natCast (C : ZMod ℓ →+* MRingOver (ZMod ℓ) ι), ZMod.natCast_self, map_zero]
    rw [hWdef, Ideal.mem_comap, map_natCast, h0]
    exact W'.zero_mem
  have hWm : IsMultiProjPrime W := by
    refine ⟨Ideal.comap_isPrime _ W', isMultiHomogIdeal_comap _ hW'h, fun k => ?_⟩
    obtain ⟨i, hi⟩ := hW'r k
    refine ⟨i, ?_⟩
    rw [hWdef, Ideal.mem_comap, map_X]
    exact hi
  have hPW : P ≤ W := Ideal.map_le_iff_le_comap.mp hle
  have hdim : ringKrullDim (MRing ι ⧸ W) = ((1 + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_red ℓ hpW, hmap, hW'd]
  have hchar : charOf W ≠ 0 := by
    intro h0
    have hg : Submodule.IsPrincipal.generator (W.comap (C : ℤ →+* MRing ι)) = 0 := Int.natAbs_eq_zero.mp h0
    have hmem : ((ℓ : ℕ) : ℤ) ∈ W.comap (C : ℤ →+* MRing ι) := by
      rw [Ideal.mem_comap, map_natCast]
      exact hpW
    rw [← Submodule.IsPrincipal.span_singleton_generator (W.comap (C : ℤ →+* MRing ι)), hg,
      Ideal.mem_span_singleton, zero_dvd_iff] at hmem
    exact (Fact.out : ℓ.Prime).ne_zero (by exact_mod_cast hmem)
  have hWp : IsProjVarF (W.map (MvPolynomial.map (Int.castRingHom (ZMod ℓ)))) 1 := by
    show IsProjVarF (W.map (red ℓ)) 1
    rw [hmap]
    exact ⟨⟨hW'p, hW'h, hW'r⟩, hW'd⟩
  have h := hN W hWm hPW hchar hdim
  rw [hGeo ℓ I hI W 1 _ hWm hpW hWp] at h
  change 0 ≤ I (W.map (red ℓ)) 1 (fun _ => α) at h
  rw [hmap] at h
  convert h using 2
  funext j
  fin_cases j
  rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
