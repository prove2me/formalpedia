-- Prove2me | solution 1 for GlobalTheory.BKReal.EhatShift.isUnit_and_mem_FilD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:59.1029+00:00
-- url     : https://prove2.me/submissions/c5a0f360-d4d6-4694-bd2f-d0a30a9c438b

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_9d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationV
import Theorems.hex_3f.hex_d4.Thm_GlobalTheory_BKReal_EhatShift_ev_eis_assoc_xi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_80.Thm_GlobalTheory_MemLoc_TiedUnif_mem_FilD_iff
import Theorems.hex_42.hex_37.Thm_GlobalTheory_MemLoc_exists_zeta_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.EhatShift
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.BKReal.EhatShift
theorem _root_.solution {a e : ℕ} [NeZero a] [NeZero e] (ϖ : PiSys l e) :
    IsUnit (algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l (ϖ.ev a (eis l a e)))) ∧
      ∀ (j : ℤ) (x : Per.BdR l), x ∈ Per.FilD l j ↔
        algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l (ϖ.ev a (eis l a e))) * x ∈ Per.FilD l (j + 1) := by
  obtain ⟨ζ, ε, h0, -, h1, hr⟩ := GlobalTheory.MemLoc.exists_zeta_eps l
  have he : ε.untilt = 1 := Subtype.ext (by
    have := hr 0
    rw [h0, map_one] at this
    exact this)
  have hE : GlobalTheory.MemLoc.IsEps ε := ⟨he, fun hh => h1 (by
    apply (algebraMap (Om l) ℂ_[l]).injective
    rw [← hr 1, map_one]
    exact congrArg Subtype.val hh)⟩
  obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := ev_eis_assoc_xi (a := a) ϖ hE
  set U := (GlobalTheory.MemLoc.TiedUnif.isUnit_xi hE).unit with hUdef
  have hU : (U : Per.BdR l) = algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l (GlobalTheory.MemLoc.xi ε)) :=
    IsUnit.unit_spec _
  have hα : algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l (ϖ.ev a (eis l a e))) =
      algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l c) * (U : Per.BdR l) := by
    rw [hU, ← map_mul, ← map_mul, hc]
  have hβ : algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l c') *
      algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l (ϖ.ev a (eis l a e))) = (U : Per.BdR l) := by
    rw [hU, ← map_mul, ← map_mul, hc']
  refine ⟨IsUnit.of_mul_eq_one
    (algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l c') * ((U⁻¹ : (Per.BdR l)ˣ) : Per.BdR l)) ?_, ?_⟩
  · rw [← mul_assoc, mul_comm _ (algebraMap _ _ (GlobalTheory.MemLoc.aDp l c')), hβ, Units.mul_inv]
  intro j x
  rw [GlobalTheory.MemLoc.TiedUnif.mem_FilD_iff hE, GlobalTheory.MemLoc.TiedUnif.mem_FilD_iff hE, ← hUdef]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨GlobalTheory.MemLoc.aDp l c * w, ?_⟩
    rw [hα, _root_.zpow_add_one, Units.val_mul, map_mul]
    ring
  · rintro ⟨w, hw⟩
    refine ⟨GlobalTheory.MemLoc.aDp l c' * w, ?_⟩
    have h2 : (U : Per.BdR l) * x = (U : Per.BdR l) * (((U ^ j : (Per.BdR l)ˣ) : Per.BdR l) *
        algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l c' * w)) := by
      calc (U : Per.BdR l) * x = algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l c') *
            (algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l (ϖ.ev a (eis l a e))) * x) := by
              rw [← mul_assoc, hβ]
        _ = algebraMap (Per.BdRp l) (Per.BdR l) (GlobalTheory.MemLoc.aDp l c') *
            (((U ^ (j + 1) : (Per.BdR l)ˣ) : Per.BdR l) * algebraMap (Per.BdRp l) (Per.BdR l) w) := by rw [hw]
        _ = _ := by rw [_root_.zpow_add_one, Units.val_mul, map_mul]; ring
    exact U.isUnit.mul_left_cancel h2
end GlobalTheory.BKReal.EhatShift
