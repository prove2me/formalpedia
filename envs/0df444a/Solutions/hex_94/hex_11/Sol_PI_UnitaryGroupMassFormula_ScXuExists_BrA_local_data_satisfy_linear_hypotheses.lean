-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScXuExists.BrA.local_data_satisfy_linear_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:48.559153+00:00
-- url     : https://prove2.me/submissions/a980dcc4-d76d-46d2-a383-d72a9379ebcb

import Definitions.hex_9c.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_SecondCoordinateVectorMemSpan
import Definitions.hex_42.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LocalDataSatisfyLinearHypotheses
import Theorems.hex_92.hex_0a.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_lat_of_inAt
import Theorems.hex_d8.hex_1c.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_cong_pair
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_83.hex_cf.Thm_P2M_PI_UnitaryGroupMassFormula_ScXuExists_vecV_smul__5475ffa01793
import Theorems.hex_da.hex_3a.Thm_PI_FinKW_LocTo_mem_local_lattice_iff
import Theorems.hex_9c.hex_94.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_adaptedProjection_psiV_mem_integers_of_mem_intAf
import Theorems.hex_37.hex_eb.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_hformE_swap
import Theorems.hex_4b.hex_6c.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_pr_int
import Theorems.hex_51.hex_a6.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_pr_rat
import Theorems.hex_93.hex_83.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_pr_vec
import Theorems.hex_6b.hex_21.Thm_PI_UnitaryGroupMassFormula_ScXuExists_BrA_psiV_hA
import Theorems.hex_69.hex_07.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_not_mem_of_coprime
import Theorems.hex_e8.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_val_nat
import Theorems.hex_df.hex_15.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_vecV_sub
import Theorems.hex_17.hex_6b.Thm_PI_UnitaryGroupMassFormula_ScXuExists_natCast_mem_max
import Theorems.hex_30.hex_82.Thm_PI_UnitaryGroupMassFormula_ScXuExists_psiV_natCast
import Theorems.hex_82.hex_94.Thm_PI_UnitaryGroupMassFormula_ScXuExists_vecV_mL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists PI.UnitaryGroupMassFormula.ScXuExists.BrA
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix PI.UnitaryGroupMassFormula.AdIndexEq PI.UnitaryGroupMassFormula.ScXuExists
open scoped TensorProduct
open Formalism.MainNotions.S PI.ScRefExists
namespace PI.UnitaryGroupMassFormula.ScXuExists.BrA
theorem _root_.solution : BridgeA := by
  intro I g r k e f z Rf hH v hv _hsum p1 hp t ht1 htz
  obtain ⟨hg, _hs, _hn, hee, hff, hef, hz, _ht, hi, hiz⟩ := hH
  have hLat : ∀ x, InAt I g 1 x →
      PI.FinKW.vecV I v x ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)) :=
    fun x hx => lat_of_inAt I v hv x hx
  have hz0 : PI.FinKW.vecV I v Rf.z0 ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)) :=
    PI.FinKW.LocTo.mem_local_lattice_iff I _ Rf.vectorsInLattice.2.1 v
  have m1 : ∀ X ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)), vec1 p1 X ∈ Lam1 I v p1 :=
    fun X hX => Submodule.subset_span ⟨X, hX, rfl⟩
  have m2 : ∀ X ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)), vec2 p1 X ∈ Lam2 I v p1 :=
    fun X hX => Submodule.subset_span ⟨X, hX, rfl⟩
  have hcong : ∀ (a : Fin I.n → I.E) (a0 : VA I), InAt I g g (a0 - incl I a) → ZMod' I g (hA I a0 Rf.z0) →
      (∃ s ∈ OV I v, p1 (hl I v (PI.FinKW.vecV I v (incl I a)) (PI.FinKW.vecV I v Rf.z0)) = (g : KV I v) * s) ∧
      (∃ s ∈ OV I v, p1 (hl I v (PI.FinKW.vecV I v Rf.z0) (PI.FinKW.vecV I v (incl I a))) = (g : KV I v) * s) := by
    intro a a0 hD hZ
    obtain ⟨c, hc, hcD⟩ := hD
    obtain ⟨w, hw, hweq⟩ := vecV_mL I v g _ hcD
    obtain ⟨q, hqI, hq⟩ := hZ
    have hval := Gl.val_nat I.F v c (Gl.not_mem_of_coprime v hc hv)
    have hD' : (c : RV I v) • (PI.FinKW.vecV I v a0 - PI.FinKW.vecV I v (incl I a)) = (g : RV I v) • w := by
      rw [← hweq, vecV_smul', psiV_natCast, Gl.vecV_sub]
    have hq' : hl I v (PI.FinKW.vecV I v a0) (PI.FinKW.vecV I v Rf.z0) =
        (g : RV I v) * PI.FinKW.psiV I v q := by
      rw [← psiV_hA, hq, map_mul, psiV_natCast]
    have hqq := adaptedProjection_psiV_mem_integers_of_mem_intAf I v _ p1 hp q hqI
    exact cong_pair I v _ p1 hp hval _ _ _ w hz0 hw hD' _ hq' hqq.1 hqq.2
  have hite : ∀ (P : Prop) [Decidable P], p1 (inclV I v (if P then 1 else 0)) = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp
  have hgK : (g : KV I v) ≠ 0 := by
    rw [← map_natCast (algebraMap I.F (KV I v)) g]
    exact (map_ne_zero _).2 (by exact_mod_cast (show g ≠ 0 by omega))
  unfold LinData LinHyp
  beta_reduce
  refine ⟨natCast_mem _ g, ?_, pr_int I v _ p1 hp, ?_, ?_, m1 _ (hLat _ hiz), m2 _ (hLat _ hiz), m1 _ hz0,
    m2 _ hz0, ?_, natCast_mem _ t, ?_, ?_, ?_, ?_⟩
  ·
    intro h
    let ginv : OV I v := ⟨(g : KV I v)⁻¹, h⟩
    have hunit : IsUnit (g : OV I v) := by
      refine isUnit_iff_exists_inv.2 ⟨ginv, Subtype.ext ?_⟩
      show ((g : OV I v) : KV I v) * (g : KV I v)⁻¹ = 1
      push_cast
      exact mul_inv_cancel₀ hgK
    exact (IsLocalRing.mem_maximalIdeal _).1 (natCast_mem_max I.F v g hv) hunit
  · intro i
    exact ⟨m1 _ (hLat _ (hi i).1), m1 _ (hLat _ (hi i).2), m2 _ (hLat _ (hi i).1), m2 _ (hLat _ (hi i).2)⟩
  · intro i j
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pr_rat, hee, map_zero, map_zero]
    · rw [pr_rat, hff, map_zero, map_zero]
    · rw [pr_rat, hef, hite]
    · rw [pr_rat, hformE_swap, hef]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pr_rat, (hz i).1, map_zero, map_zero]
    · rw [pr_rat, (hz i).2, map_zero, map_zero]
    · rw [pr_rat, hformE_swap, (hz i).1, map_zero, map_zero, map_zero]
    · rw [pr_rat, hformE_swap, (hz i).2, map_zero, map_zero, map_zero]
  ·
    obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.1 ht1
    refine ⟨((-q : ℤ) : KV I v), intCast_mem _ _, ?_⟩
    have h2 := congrArg (Int.cast : ℤ → KV I v) hq
    push_cast at h2 ⊢
    linear_combination -h2
  · rw [pr_rat, htz]
    simp only [map_neg, map_natCast]
  · intro i
    obtain ⟨⟨s1, hs1, e1⟩, ⟨s2, hs2, e2⟩⟩ := hcong (e i) (Rf.e0 i) (Rf.basisApprox i).1 (Rf.formsAtZero.2 i).1
    obtain ⟨⟨s3, hs3, e3⟩, ⟨s4, hs4, e4⟩⟩ := hcong (f i) (Rf.f0 i) (Rf.basisApprox i).2 (Rf.formsAtZero.2 i).2
    exact ⟨⟨s1, hs1, by rw [pr_vec]; exact e1⟩, ⟨s3, hs3, by rw [pr_vec]; exact e3⟩,
      ⟨s2, hs2, by rw [pr_vec]; exact e2⟩, ⟨s4, hs4, by rw [pr_vec]; exact e4⟩⟩
  · obtain ⟨q, hqI, hq⟩ := Rf.formsAtZero.1
    refine ⟨p1 (PI.FinKW.psiV I v q), (adaptedProjection_psiV_mem_integers_of_mem_intAf I v _ p1 hp q hqI).1, ?_⟩
    rw [pr_vec, ← psiV_hA]
    have h2 := congrArg (fun y => p1 (PI.FinKW.psiV I v y)) hq
    simp only [map_add, map_one, map_mul, map_natCast] at h2
    exact h2
end PI.UnitaryGroupMassFormula.ScXuExists.BrA
