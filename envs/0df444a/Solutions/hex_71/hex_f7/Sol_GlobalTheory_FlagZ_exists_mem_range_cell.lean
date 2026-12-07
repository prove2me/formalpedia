-- Prove2me | solution 1 for GlobalTheory.FlagZ.exists_mem_range_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:39:16.214004+00:00
-- url     : https://prove2.me/submissions/9f89a7e0-e606-46e4-821d-df6f7879476d

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_fe.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjectiveStatement
import Definitions.hex_cb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermRowsLeadingMinorsNeZeroOfDetNeZero
import Definitions.hex_89.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExistsStatement
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Theorems.hex_22.hex_bc.Thm_GlobalTheory_FlagZ_exists_flagPt_eq_comp_cell
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c9.hex_46.Thm_GlobalTheory_FlagZ_evalGL_map_univGL
import Theorems.hex_e7.hex_20.Thm_GlobalTheory_T_flag_orbit_map_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1))
    (x : Part a l) : ∃ w : ι → Equiv.Perm (Fin N), x ∈ Set.range (cell a l w) := by
  obtain ⟨p, rfl⟩ := GlobalTheory.T.flag_orbit_map_surjective ι κ N a l x
  let q : PrimeSpectrum (GLRing ι N) := p
  let ψ : GLRing ι N →+* q.asIdeal.ResidueField := algebraMap _ _
  obtain ⟨w, φ, h⟩ := exists_flagPt_eq_comp_cell a l fun τ => GeneralLinearGroup.map ψ (univGL ι N τ)
  rw [flagPt, evalGL_map_univGL] at h
  let o : Sp q.asIdeal.ResidueField := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
  have hp : spMap ψ o = p := by
    apply PrimeSpectrum.ext
    change Ideal.comap ψ ⊥ = q.asIdeal
    exact Ideal.ker_algebraMap_residueField _
  refine ⟨w, spMap φ o, ?_⟩
  rw [← hp, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
end GlobalTheory.FlagZ
