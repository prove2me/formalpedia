-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.isOpen_cong
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:54:55.722822+00:00
-- url     : https://prove2.me/submissions/1aae654c-04c5-4630-9e05-4ff981963149

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_b8.hex_68.Thm_GlobalTheory_CongOpenSmall_mem_cong_of
import Theorems.hex_8e.hex_ee.Thm_ReciprocityTheory_GeneralLinearIntegers_GeneralLinearIntegersOpenCompact_isOpen_integers
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
theorem cong_mem_nhds (t : w.adicCompletionIntegers E) (ht : (t : w.adicCompletion E) ≠ 0) :
    (cong w a t : Set (GL (Fin a) (w.adicCompletion E))) ∈ 𝓝 (1 : GL (Fin a) (w.adicCompletion E)) := by
  have hv : Valued.v (t : w.adicCompletion E) ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have hnb : ∀ x : w.adicCompletion E, {y | Valued.v (y - x) ≤ Valued.v (t : w.adicCompletion E)} ∈ 𝓝 x :=
    fun x => by
    have hc : Continuous fun y : w.adicCompletion E => (t : w.adicCompletion E)⁻¹ * (y - x) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have hO : (w.adicCompletionIntegers E : Set (w.adicCompletion E)) ∈ 𝓝 (0 : w.adicCompletion E) :=
      (ReciprocityTheory.GeneralLinearIntegers.GeneralLinearIntegersOpenCompact.isOpen_integers w).mem_nhds (zero_mem _)
    have h0 := hc.tendsto x
    rw [sub_self, mul_zero] at h0
    refine mem_of_superset (h0 hO) fun y hy => ?_
    have hy' := (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 E) E w).1 hy
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hv), mul_one] at hy'
    exact hy'
  have hc1 : ∀ i j, Tendsto (fun g : GL (Fin a) (w.adicCompletion E) => (g : Matrix (Fin a) (Fin a) _) i j) (𝓝 1)
      (𝓝 ((1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j)) := fun i j => by
    have := (Units.continuous_val.matrix_elem i j).tendsto (1 : GL (Fin a) (w.adicCompletion E))
    simpa using this
  have hc2 : ∀ i j, Tendsto (fun g : GL (Fin a) (w.adicCompletion E) => (↑g⁻¹ : Matrix (Fin a) (Fin a) _) i j)
      (𝓝 1) (𝓝 ((1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j)) := fun i j => by
    have := (Units.continuous_coe_inv.matrix_elem i j).tendsto (1 : GL (Fin a) (w.adicCompletion E))
    simpa using this
  have hev : ∀ᶠ g : GL (Fin a) (w.adicCompletion E) in 𝓝 1, ∀ i j,
      Valued.v ((g : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) ∧
      Valued.v ((↑g⁻¹ : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      ((hc1 i j).eventually (hnb _)).and ((hc2 i j).eventually (hnb _))
  exact mem_of_superset hev fun g hg => mem_cong_of t g hg
end GlobalTheory.CongOpenSmall
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
theorem solution (t : w.adicCompletionIntegers E) (ht : (t : w.adicCompletion E) ≠ 0) :
    IsOpen (cong w a t : Set (GL (Fin a) (w.adicCompletion E))) := by
  exact Subgroup.isOpen_of_mem_nhds _ (cong_mem_nhds t ht)
