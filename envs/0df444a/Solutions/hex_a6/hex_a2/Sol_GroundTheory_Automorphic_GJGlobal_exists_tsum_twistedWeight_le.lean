-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_tsum_twistedWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:26:49.264188+00:00
-- url     : https://prove2.me/submissions/27d3499d-8926-432c-8fcb-01e8c132671d

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_6c.hex_46.Thm_GroundTheory_Automorphic_GJGlobal_exists_ideal_mul_mul
import Theorems.hex_d4.hex_b8.Thm_GroundTheory_Automorphic_GJGlobal_latticeWeight_nonneg
import Theorems.hex_7c.hex_1c.Thm_GroundTheory_Automorphic_GJGlobal_summable_latticeWeight
import Theorems.hex_e0.hex_6e.Thm_GroundTheory_Automorphic_GJGlobal_twistedWeight_nonneg
import Theorems.hex_85.hex_01.Thm_GroundTheory_Automorphic_GJGlobal_twistedWeight_le
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Q : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[K])} (hQ : IsCompact Q)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {M : ℕ}
    (hM : Module.finrank ℝ (Fin n × Fin n → mixedEmbedding.mixedSpace K) < M) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ x y : AdelicGLn.AdelicGL K n,
      finMat (x : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q →
      finMat ((y⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q →
      Summable (twistedWeight I M x y) ∧
      ∑' ξ, twistedWeight I M x y ξ ≤ ((1 + infNorm (x : Matrix (Fin n) (Fin n) 𝔸[K])) *
        (1 + infNorm ((y⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))) ^ M * S := by
  obtain ⟨J, hJ⟩ := exists_ideal_mul_mul hQ I
  have hs := summable_latticeWeight (n := n) J hM
  refine ⟨∑' ξ : Matrix (Fin n) (Fin n) K, latticeWeight J M ξ, tsum_nonneg (latticeWeight_nonneg J M), fun x y hx hy => ?_⟩
  have hle := twistedWeight_le hJ M hx hy
  have hs' := hs.mul_left (((1 + infNorm (x : Matrix (Fin n) (Fin n) 𝔸[K])) *
      (1 + infNorm ((y⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))) ^ M)
  have hsum : Summable (twistedWeight I M x y) :=
    hs'.of_nonneg_of_le (twistedWeight_nonneg I M x y) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs').trans (le_of_eq (tsum_mul_left))⟩
end GroundTheory.Automorphic.GJGlobal
