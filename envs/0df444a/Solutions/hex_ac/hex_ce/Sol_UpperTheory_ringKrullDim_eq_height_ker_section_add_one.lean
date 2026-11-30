-- Prove2me | solution 1 for UpperTheory.ringKrullDim_eq_height_ker_section_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:11:09.201063+00:00
-- url     : https://prove2.me/submissions/3540464a-187b-4341-a2bf-ff27d07757ca

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_48.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RingKrullDimMvPowerSeriesFinField
import Definitions.hex_10.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsFiniteInjectiveMvPowerSeriesCompatibleSect
import Definitions.hex_18.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegrallyClosedPowerSeries
import Definitions.hex_64.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RingKrullDimEqHeightKerSectionAddOne
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5d.hex_a2.Thm_GlobalTheory_PowerSeriesNormal_isIntegrallyClosed_powerSeries
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_fb.hex_0d.Thm_UpperTheory_exists_finite_injective_mvPowerSeries_compatible_section
import Theorems.hex_db.hex_10.Thm_UpperTheory_ringKrullDim_mvPowerSeries_fin_field
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing UpperTheory.V.Alg
private theorem normal_mv (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv.symm
  | succ n ih =>
    have : IsDomain (MvPowerSeries (Fin n) R) := NoZeroDivisors.to_isDomain _
    have := GlobalTheory.PowerSeriesNormal.isIntegrallyClosed_powerSeries (MvPowerSeries (Fin n) R)
    exact IsIntegrallyClosed.of_equiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv.symm
private theorem ht_const (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] (n : ℕ) :
    (n : ℕ∞) ≤ (RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) O →+* O)).height := by
  let x : MvPowerSeries (Fin n) O →ₐ[O] O :=
    { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) O →+* O) with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  let φ : MvPowerSeries (Fin n) O →ₐ[O] MvPowerSeries (Fin n) (FractionRing O) :=
    { (MvPowerSeries.map (algebraMap O (FractionRing O))) with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  have hφ : ∀ a, φ a = MvPowerSeries.map (algebraMap O (FractionRing O)) a := fun _ => rfl
  refine UpperTheory.ringKrullDim_mvPowerSeries_fin_field O (FractionRing O) (MvPowerSeries (Fin n) O) x n φ MvPowerSeries.X 1
    one_ne_zero (fun a => ?_) (fun i => ?_)
  · rw [hφ, MvPowerSeries.constantCoeff_map]; rfl
  · rw [hφ]; simp
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
namespace UpperTheory
theorem _root_.solution :
    ∀ (O S : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CommRing S] [IsDomain S] [Algebra O S] [IsCO O S] (x : S →ₐ[O] O), ringKrullDim S = ((RingHom.ker x).height : WithBot ℕ∞) + 1 := by
  intro O S _ _ _ _ _ _ _ hS x
  have hn : IsNoetherianRing S := hS.toIsNoetherian
  have hl : IsLocalHom (algebraMap O S) := IsCO.isLocalHom
  obtain ⟨d, F, hinj, hfin, hd, hF⟩ := UpperTheory.exists_finite_injective_mvPowerSeries_compatible_section O S x
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime _
  refine le_antisymm ?_ ?_
  · let A := MvPowerSeries (Fin d) O
    letI : Algebra A S := F.toRingHom.toAlgebra
    haveI : Module.Finite A S := hfin
    haveI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).2 hinj
    haveI : IsIntegrallyClosed A := normal_mv O d
    let p : Ideal A := RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin d) O →+* O)
    haveI : p.IsPrime := RingHom.ker_isPrime _
    haveI : (RingHom.ker x).LiesOver p := ⟨by
      ext a
      rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← hF]
      rfl⟩
    have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p (RingHom.ker x)
    have h2 : (d : ℕ∞) ≤ (RingHom.ker x).height := by
      rw [h1]; exact (ht_const O d).trans le_self_add
    rw [hd]
    have h3 : ((d + 1 : ℕ) : ℕ∞) ≤ (RingHom.ker x).height + 1 := by
      push_cast; gcongr
    exact_mod_cast h3
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hlt : RingHom.ker x < maximalIdeal S := by
      refine lt_of_le_of_ne (le_maximalIdeal Ideal.IsPrime.ne_top') fun h => ?_
      have h1 : algebraMap O S π ∈ maximalIdeal S := fun h => hπ.not_isUnit (IsLocalHom.map_nonunit π h)
      rw [← h, RingHom.mem_ker, AlgHom.commutes] at h1
      exact hπ.ne_zero h1
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_add_one_le_of_lt_of_isPrime hlt
end UpperTheory
