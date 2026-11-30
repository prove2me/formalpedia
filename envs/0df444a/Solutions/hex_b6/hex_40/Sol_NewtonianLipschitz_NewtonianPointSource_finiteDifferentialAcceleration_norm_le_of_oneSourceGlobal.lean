-- Prove2me | solution 1 for NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_norm_le_of_oneSourceGlobal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:48:44.726642+00:00
-- url     : https://prove2.me/submissions/023bf302-0751-4ed8-822d-6a5059f59bff

module
public import Definitions.hex_cc.hex_7b.Def_NewtonianLipschitz_CrossFaceTwoHop
public import Definitions.hex_12.hex_8a.Def_NewtonianLipschitz_FiniteSources
public import Definitions.hex_82.hex_54.Def_NewtonianLipschitz_ConditionalFiniteSource
public import Theorems.hex_7d.hex_2f.Thm_NewtonianLipschitz_NewtonianPointSource_exactDifferentialAcceleration_eq_sub
public import Theorems.hex_51.hex_a0.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_cons
public import Theorems.hex_9e.hex_3c.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_nil
public import Theorems.hex_ba.hex_a4.Thm_NewtonianLipschitz_coordinateAbs_apply
public import Theorems.hex_b1.hex_c7.Thm_NewtonianLipschitz_cycleIndex_one
public import Theorems.hex_a4.hex_a9.Thm_NewtonianLipschitz_cycleIndex_two
public import Theorems.hex_43.hex_d0.Thm_NewtonianLipschitz_cycleIndex_zero
public import Theorems.hex_a7.hex_26.Thm_NewtonianLipschitz_cycleVec_one
public import Theorems.hex_a7.hex_46.Thm_NewtonianLipschitz_cycleVec_two
public import Theorems.hex_8c.hex_57.Thm_NewtonianLipschitz_cycleVec_zero
public import Theorems.hex_db.hex_93.Thm_NewtonianLipschitz_normalizedVector_one
public import Theorems.hex_d1.hex_0f.Thm_NewtonianLipschitz_normalizedVector_two
public import Theorems.hex_cc.hex_48.Thm_NewtonianLipschitz_normalizedVector_zero
public import Theorems.hex_2a.hex_04.Thm_NewtonianLipschitz_ofLp_toPhysicalVec3
public import Theorems.hex_4f.hex_82.Thm_NewtonianLipschitz_swapYZIndex_one
public import Theorems.hex_71.hex_77.Thm_NewtonianLipschitz_swapYZIndex_two
public import Theorems.hex_16.hex_79.Thm_NewtonianLipschitz_swapYZIndex_zero
public import Theorems.hex_0d.hex_cf.Thm_NewtonianLipschitz_swapYZVec_one
public import Theorems.hex_ef.hex_7b.Thm_NewtonianLipschitz_swapYZVec_two
public import Theorems.hex_64.hex_d5.Thm_NewtonianLipschitz_swapYZVec_zero
public import Theorems.hex_a2.hex_de.Thm_NewtonianLipschitz_toPhysicalVec3_apply
public import Theorems.hex_66.hex_95.Thm_NewtonianLipschitz_toPhysicalVec3_zero
attribute [local simp] NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_cons
attribute [local simp] NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_nil
attribute [local simp] NewtonianLipschitz.coordinateAbs_apply
attribute [local simp] NewtonianLipschitz.cycleIndex_one
attribute [local simp] NewtonianLipschitz.cycleIndex_two
attribute [local simp] NewtonianLipschitz.cycleIndex_zero
attribute [local simp] NewtonianLipschitz.cycleVec_one
attribute [local simp] NewtonianLipschitz.cycleVec_two
attribute [local simp] NewtonianLipschitz.cycleVec_zero
attribute [local simp] NewtonianLipschitz.normalizedVector_one
attribute [local simp] NewtonianLipschitz.normalizedVector_two
attribute [local simp] NewtonianLipschitz.normalizedVector_zero
attribute [local simp] NewtonianLipschitz.ofLp_toPhysicalVec3
attribute [local simp] NewtonianLipschitz.swapYZIndex_one
attribute [local simp] NewtonianLipschitz.swapYZIndex_two
attribute [local simp] NewtonianLipschitz.swapYZIndex_zero
attribute [local simp] NewtonianLipschitz.swapYZVec_one
attribute [local simp] NewtonianLipschitz.swapYZVec_two
attribute [local simp] NewtonianLipschitz.swapYZVec_zero
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_apply
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_zero



set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
namespace NewtonianLipschitz
namespace NewtonianPointSource
theorem _root_.solution
    (hOne : oneSourceGlobalCandidateBound)
    (sources : List (ℝ → NewtonianPointSource))
    (t : ℝ) (q : Vec3) (d : ℝ) (hd : 0 < d) :
    (∀ source ∈ sources,
      d ≤ ‖(source t).displacement‖ ∧
      d ≤ ‖(source t).displacement + q‖) →
    ‖NewtonianPointSource.finiteDifferentialAcceleration sources t q‖ ≤
      ((1 / d ^ 3) *
        ((sources.map (fun source =>
          (source t).gravitationalParameter)).sum * candidateMaximum)) *
        ‖q‖ := by
  induction sources with
  | nil =>
      intro _
      simp only [NewtonianPointSource.finiteDifferentialAcceleration_nil,
        List.map_nil, List.sum_nil, zero_mul, mul_zero, norm_zero, le_refl]
  | cons source rest ih =>
      intro hsafe
      have hheadsafe :
          d ≤ ‖(source t).displacement‖ ∧
            d ≤ ‖(source t).displacement + q‖ :=
        hsafe source (by simp)
      have hrestsafe :
          ∀ s ∈ rest,
            d ≤ ‖(s t).displacement‖ ∧
              d ≤ ‖(s t).displacement + q‖ := by
        intro s hs
        exact hsafe s (by simp [hs])
      have hhead :
          ‖(source t).exactDifferentialAcceleration q‖ ≤
            ((1 / d ^ 3) *
              ((source t).gravitationalParameter * candidateMaximum)) *
                ‖q‖ := by
        rw [(source t).exactDifferentialAcceleration_eq_sub]
        simpa only [add_sub_cancel_left] using
          (hOne (source t)
            ((source t).displacement + q)
            (source t).displacement d hd hheadsafe.2 hheadsafe.1)
      have htail := ih hrestsafe
      calc
        ‖NewtonianPointSource.finiteDifferentialAcceleration
            (source :: rest) t q‖ =
          ‖(source t).exactDifferentialAcceleration q +
            NewtonianPointSource.finiteDifferentialAcceleration rest t q‖ := by
          rw [NewtonianPointSource.finiteDifferentialAcceleration_cons]
        _ ≤ ‖(source t).exactDifferentialAcceleration q‖ +
              ‖NewtonianPointSource.finiteDifferentialAcceleration rest t q‖ :=
          norm_add_le _ _
        _ ≤ ((1 / d ^ 3) *
              ((source t).gravitationalParameter * candidateMaximum)) * ‖q‖ +
            ((1 / d ^ 3) *
              ((rest.map (fun s =>
                (s t).gravitationalParameter)).sum * candidateMaximum)) * ‖q‖ :=
          add_le_add hhead htail
        _ = ((1 / d ^ 3) *
              (((source :: rest).map (fun s =>
                (s t).gravitationalParameter)).sum * candidateMaximum)) *
                ‖q‖ := by
          simp only [List.map_cons, List.sum_cons]
          ring
end NewtonianPointSource
end NewtonianLipschitz
