-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.dual_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:22.200759+00:00
-- url     : https://prove2.me/submissions/0fe16b55-b179-4f0a-8e4f-ac96ff21e3b7

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_d7.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_algebraMap_ne_zero
import Theorems.hex_1b.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_sig_int
import Theorems.hex_e4.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_sig_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_16.hex_d6.Thm_Formalism_L2_DIV_lc_mem_colLat_one
import Theorems.hex_a3.hex_db.Thm_Formalism_L2_DIV_lc_mem_one_iff
import Theorems.hex_f5.hex_20.Thm_Formalism_L2_DIV_lc_sandwich
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K)
    (L : Submodule (𝓞 K) (Fin n → K)) (hL : Submodule.IsLattice K L) :
    Submodule.span K ((Submodule.span (𝓞 K) (Formalism.BasicNotions.dualSet σ J L) : Submodule (𝓞 K) (Fin n → K)) :
      Set (Fin n → K)) = ⊤ := by
  classical
  obtain ⟨d0, hd0, h1, -⟩ := lc_sandwich L hL
  obtain ⟨d0', hd0'⟩ := sig_int σ d0
  have hd0'0 : d0' ≠ 0 := by
    intro h
    apply sig_ne_zero σ hd0
    rw [← hd0', h, map_zero]
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨e, he⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 K))
    (Finset.univ.image fun p : Fin n × Fin n => J p.1 p.2 * z p.2)
  set c : K := algebraMap (𝓞 K) K d0' * algebraMap (𝓞 K) K (e : 𝓞 K) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (algebraMap_ne_zero hd0'0) (algebraMap_ne_zero (nonZeroDivisors.ne_zero e.2))
  have hmem : c • z ∈ Formalism.BasicNotions.dualSet σ J L := by
    intro x hx
    have hx' := (lc_mem_colLat_one _).1 (h1 x hx)
    unfold Formalism.UG.hform
    refine Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ => ?_
    obtain ⟨r, hr⟩ := (lc_mem_one_iff _).1 (hx' i)
    obtain ⟨r', hr'⟩ := sig_int σ r
    obtain ⟨q, hq⟩ := he (J i j * z j) (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
    refine ⟨r' * q, ?_⟩
    rw [map_mul, hr', hq, hr, Pi.smul_apply, Algebra.smul_def, map_mul, ← hd0', Pi.smul_apply, smul_eq_mul,
      Algebra.smul_def, hc]
    ring
  have e2 : z = c⁻¹ • (c • z) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span hmem))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
