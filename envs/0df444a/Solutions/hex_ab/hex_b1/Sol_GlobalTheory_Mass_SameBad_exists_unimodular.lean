-- Prove2me | solution 1 for GlobalTheory.Mass.SameBad.exists_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:39.998497+00:00
-- url     : https://prove2.me/submissions/46f8c41d-47f0-4319-8be0-0b53cad45953

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_ed.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExtensionTotallyDefiniteHermitianStatement
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaximalIntegralHermitianLatticeOrthonormalStatement
import Definitions.hex_8f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeBadPrimesIffGramDetStatement
import Definitions.hex_b1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemHcompl
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_70.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteHermitianIsometricOfSameBadPrimes
import Theorems.hex_2f.hex_2e.Thm_GlobalTheory_Mass_SameBad_nondeg_of_PD
import Theorems.hex_e0.hex_a5.Thm_GlobalTheory_Mass_SameBad_exists_intLat
import Theorems.hex_21.hex_77.Thm_GlobalTheory_Mass_SameBad_exists_basis_ext
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual
import Theorems.hex_e5.hex_5b.Thm_GlobalTheory_Mass_LocWitt_star_int
import Theorems.hex_00.hex_d1.Thm_GlobalTheory_MaxLatStruct_star_int
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_T_exists_maximal_integralHermitianLattice_orthonormal_maximal
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_T_maximalHermitianLattice_badPrimes_iff_gramDet
import Theorems.hex_29.hex_2f.Thm_ReciprocityTheory_ChartRestriction_L3_StandardSymmetricSums_star_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.SameBad
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.Mass.SameBad
theorem _root_.solution [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (hK : IsCMUnram K) {h : V →ₗ⋆[K] V →ₗ[K] K} {β : K} (hs : (ext h β).IsSymm) (hp : PD (ext h β))
    {n : ℕ} (b : Module.Basis (Fin n) K V)
    (hP : ∀ P : Ideal (𝓞 K), P.IsMaximal → conjIdeal (K := K) P = P →
      NormUnit P ((Matrix.of fun i l => h (b i) (b l)).det * β)) :
    ∃ L : Submodule (𝓞 K) (V × K), Submodule.IsLattice K L ∧ IsUnimodular (ext h β) L := by
  have nd := nondeg_of_PD _ hp
  obtain ⟨M, hM⟩ := exists_intLat (ext h β)
  obtain ⟨L, hL, -⟩ := (GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K (V × K) (ext h β) hK hs nd).1 M hM
  obtain ⟨j, c, hc⟩ := exists_basis_ext h β b
  refine ⟨L, hL.1.1, (locDual (𝓞 K) K (V × K) (ext h β) hs
    (fun r => LocWitt.star_int r) L hL.1.1.fg).2.2 fun P hm => ?_⟩
  by_contra hu
  have := (GlobalTheory.T.maximalHermitianLattice_badPrimes_iff_gramDet K (V × K) (ext h β) hK hs nd L hL j c P hm).1 ⟨hm, hu⟩
  rw [hc] at this
  exact this.2 (hP P hm this.1)
end GlobalTheory.Mass.SameBad
