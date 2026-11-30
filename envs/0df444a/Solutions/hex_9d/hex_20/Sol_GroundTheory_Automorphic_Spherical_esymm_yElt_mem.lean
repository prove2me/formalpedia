-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.esymm_yElt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:28:28.238975+00:00
-- url     : https://prove2.me/submissions/1a1a567a-b79d-454c-86bd-a395b1f3ee27

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_10.hex_be.Thm_GroundTheory_Automorphic_Spherical_satake_minusculeHecke
import Theorems.hex_d0.hex_84.Thm_GroundTheory_Automorphic_Spherical_prod_yElt
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (k : ℕ) :
    (Finset.univ.val.map (yElt F (n := n))).esymm k ∈ (satakeHom μ (F := F) (n := n)).range := by
  classical
  have hK : (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (measureReal_compactOpen_pos μ (isCompact_integralGL F n) (isOpen_integralGL F n)).ne'
  rw [Finset.esymm_map_val]
  have : ∑ S ∈ Finset.univ.powersetCard k, ∏ i ∈ S, yElt F i =
      ((qF F : ℂ) ^ k.choose 2 * (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)⁻¹) •
        satake μ (minusculeHecke μ k) := by
    rw [satake_minusculeHecke, smul_smul, mul_assoc, inv_mul_cancel₀ hK, mul_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [prod_yElt, (Finset.mem_powersetCard.1 hS).2, smul_smul, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Pairs S)]
    push_cast
    rfl
  rw [this]
  exact Subalgebra.smul_mem _ (AlgHom.mem_range_self _ _) _
end GroundTheory.Automorphic.Spherical
