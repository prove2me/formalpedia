-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_key_4424c9fdddd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:37.814716+00:00
-- url     : https://prove2.me/submissions/7f03a12b-727d-4782-a16a-70ea801db09c

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_34.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f
import Theorems.hex_7b.hex_22.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_comp_3f781ccd1395
import Theorems.hex_ba.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ker_subst_le_b75c54546dee
import Theorems.hex_c0.hex_de.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_mul_mem_range_335d48c97c90
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {n : ℕ} (α : T → k) (M : T → Fin (n + 2) → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (hM : LinFormsIndep M) (c : T) (j₀ : Fin (n + 2)) (h : M c j₀ ≠ 0) (s : T)
    (g : MRing (stackedBlocks T)) (hg : g ∈ linPrime α (cutForms M c j₀)) :
    ∃ (N : ℕ) (h' : MRing (stackedBlocks T)), graphFirst s ^ N * g - graphSecond c * h' ∈ linPrime α M := by
  have h1 : subst M c j₀ (linPointMap α M g) = 0 := by
    rw [linPrime, RingHom.mem_ker, ← subst_comp] at hg
    exact hg
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (ker_subst_le M c j₀ h _ h1)
  obtain ⟨N, hN⟩ := mul_mem_range α M hα hM a
  obtain ⟨h', hh'⟩ := hN (α s ^ (N + 1))
  refine ⟨N + 1, h', ?_⟩
  rw [linPrime, RingHom.mem_ker, map_sub, map_mul, map_mul, map_pow, LinPrimeExample.linPointMap_first,
    linPointMap_graphSecond, hh', ← ha, map_pow]
  ring
end GroundTheory.Heights₂.Heights.LinearPrimeSection
