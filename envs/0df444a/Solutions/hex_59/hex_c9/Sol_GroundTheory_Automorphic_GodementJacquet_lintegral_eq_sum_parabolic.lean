-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.lintegral_eq_sum_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:07.402413+00:00
-- url     : https://prove2.me/submissions/55a098e4-a41b-41a7-90e2-71b19a2bac60

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_e9.hex_ae.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_eq_sum_coset
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_8f.hex_5c.Thm_GroundTheory_Automorphic_Measures_lintegral_mul_prod_eq
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_3c.hex_fe.Thm_P2M_GroundTheory_Automorphic_Parabolic_exists_blockUpper_mul_integralGL__7c8211cc1088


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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
variable [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (μG : Measure (GL (Fin n) F)) [μG.IsHaarMeasure]
    (μP : Measure (blockUpper F n β)) [μP.IsHaarMeasure]
    (μK : Measure (integralGL F n)) [μK.IsHaarMeasure] {r : ℕ}
    [Fintype (integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n))]
    {h : GL (Fin n) F → ℝ≥0∞} (hh : Measurable h)
    (hr : ∀ g, ∀ k ∈ congruenceSubgroup F n r, h (g * k) = h g) :
    μG (integralGL F n) * (μK ((congruenceSubgroup F n r).subgroupOf (integralGL F n)) *
      ∑ q : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n),
        ∫⁻ p, h ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F)) ∂μP) =
      μP (Subtype.val ⁻¹' (integralGL F n : Set (GL (Fin n) F))) * μK Set.univ *
        ∫⁻ g, h g ∂μG := by
  classical
  have : BorelSpace (integralGL F n) := Subtype.borelSpace _
  have hLo : IsOpen (((congruenceSubgroup F n r).subgroupOf (integralGL F n) : Subgroup (integralGL F n)) : Set (integralGL F n)) :=
    (isOpen_congruenceSubgroup F n r).preimage continuous_subtype_val
  rw [← Measures.lintegral_mul_prod_eq (blockUpper F n β) (integralGL F n)
    (Measures.isClosed_blockUpper F n β) (isOpen_integralGL F n) (isCompact_integralGL F n)
    (fun g => exists_blockUpper_mul_integralGL' g) μG μP μK hh]
  congr 1
  have hinner : ∀ p : blockUpper F n β, ∫⁻ k, h ((p : GL (Fin n) F) * k) ∂μK =
      μK ((congruenceSubgroup F n r).subgroupOf (integralGL F n)) * ∑ q : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n),
        h ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F)) := fun p =>
    lintegral_eq_sum_coset μK _ hLo (u := fun k => h ((p : GL (Fin n) F) * k)) fun k l hl => by
      show h ((p : GL (Fin n) F) * ((k * l : integralGL F n) : GL (Fin n) F)) =
        h ((p : GL (Fin n) F) * (k : GL (Fin n) F))
      rw [Subgroup.coe_mul, ← mul_assoc]
      exact hr _ _ (Subgroup.mem_subgroupOf.1 hl)
  simp_rw [hinner]
  have hmeas : ∀ q : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n), Measurable fun p : blockUpper F n β =>
      h ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F)) := fun q =>
    hh.comp (continuous_subtype_val.mul continuous_const).measurable
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun q _ => hmeas q),
    lintegral_finsetSum _ fun q _ => hmeas q]
end GroundTheory.Automorphic.GodementJacquet
