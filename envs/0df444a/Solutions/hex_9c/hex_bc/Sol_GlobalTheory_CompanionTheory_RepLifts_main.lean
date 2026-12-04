-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:28:28.519663+00:00
-- url     : https://prove2.me/submissions/38acea3a-5010-475f-888c-82d6dfcf64b4

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Theorems.hex_38.hex_e8.Thm_GlobalTheory_CompanionTheory_RepLifts_cupList_diff
import Theorems.hex_d1.hex_01.Thm_GlobalTheory_CompanionTheory_RepLifts_rep_of_bd
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_RepLifts_rU_sub_mem
import Theorems.hex_ca.hex_5a.Thm_GlobalTheory_CompanionTheory_RepLifts_lg_shift
import Theorems.hex_12.hex_c2.Thm_GlobalTheory_CompanionTheory_RepLifts_dlogC_eq
import Theorems.hex_9d.hex_01.Thm_GlobalTheory_CompanionTheory_RepLifts_plogK_mem
import Theorems.hex_54.hex_44.Thm_GlobalTheory_CompanionTheory_RepLifts_d_dlogC
import Theorems.hex_91.hex_50.Thm_GlobalTheory_CompanionTheory_RepLifts_d_zeroC
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_fe.hex_77.Thm_GlobalTheory_CompanionTheory_ConeZcls_J_nil
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepLifts
open GlobalTheory.CompanionTheory.CupRep
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {Q : ObjectProperty (Thick (smFun X q))}
open GlobalTheory.CompanionTheory.ConeZcls
namespace GlobalTheory.CompanionTheory.RepLifts
theorem _root_.solution : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    (Q : ObjectProperty (Thick (smFun X q))) (s : ℕ), (∀ T, Q T → T.pdPow s = ⊥) → ∀ {m : ℕ}
    (ĝ ĝ' : Fin m → ∀ T : Q.FullSubcategory, T.obj.B),
    (∀ k T, IsUnit (ĝ k T)) →
    (∀ k (T T' : Q.FullSubcategory) (f : T ⟶ T'), ĝ k T' - f.hom.φ (ĝ k T) ∈ T'.obj.J) →
    (∀ k T, ĝ k T - ĝ' k T ∈ T.obj.J) →
    ∀ c, Rep (sFil Q m) (sFil Q ((m : ℤ) + 1)) (cupListC (sP Q).A fun k => dlogC Q s (ĝ k)) c →
      Rep (sFil Q m) (sFil Q ((m : ℤ) + 1)) (cupListC (sP Q).A fun k => dlogC Q s (ĝ' k)) c := by
  intro K _ _ X q Q s hs m ĝ ĝ' hu hc hJ c hrep
  have hs' : ∀ T : Q.FullSubcategory, T.obj.pdPow s = ⊥ := fun T => hs _ T.property
  have hF := GlobalTheory.CompanionTheory.DPFil.isFil_sFil Q
  choose v hv using hu
  obtain rfl : ĝ = fun k T => (v k T : T.obj.B) := by
    funext k T
    exact (hv k T).symm
  have hun : ∀ (T : Q.FullSubcategory) (x : T.obj.B), x ∈ T.obj.J → IsUnit (1 + x) := by
    intro T x hx
    have hn : IsNilpotent x := by
      obtain ⟨n, hn⟩ := J_nil T.obj
      refine ⟨n, ?_⟩
      have h1 : x ^ n ∈ T.obj.J ^ n := Ideal.pow_mem_pow hx n
      rw [hn] at h1
      simpa using h1
    exact hn.isUnit_one_add
  have he : ∀ k (T : Q.FullSubcategory), ∃ e : T.obj.Bˣ, (e : T.obj.B) - 1 ∈ T.obj.J ∧
      ĝ' k T = ((v k T * e : T.obj.Bˣ) : T.obj.B) := by
    intro k T
    have hx : -(((v k T)⁻¹ : T.obj.Bˣ) : T.obj.B) * ((v k T : T.obj.B) - ĝ' k T) ∈ T.obj.J :=
      T.obj.J.mul_mem_left _ (hJ k T)
    obtain ⟨e, he⟩ := hun T _ hx
    refine ⟨e, by rw [he, add_sub_cancel_left]; exact hx, ?_⟩
    have hvi : (v k T : T.obj.B) * (((v k T)⁻¹ : T.obj.Bˣ) : T.obj.B) = 1 := Units.mul_inv _
    rw [Units.val_mul, he]
    linear_combination ((v k T : T.obj.B) - ĝ' k T) * hvi
  choose e he1 he2 using he
  obtain rfl : ĝ' = fun k T => ((v k T * e k T : T.obj.Bˣ) : T.obj.B) := by
    funext k T
    exact he2 k T
  let a : Fin m → ∀ T : Q.FullSubcategory, T.obj.B := fun k T => plogK T.obj.δ s ((e k T : T.obj.B) - 1)
  let α : Fin m → CH.Cn (CH.modF (sP Q).A) 0 := fun k => zeroC Q (a k)
  have key : (fun k => dlogC Q s fun T => ((v k T * e k T : T.obj.Bˣ) : T.obj.B)) =
      fun k => dlogC Q s (fun T => (v k T : T.obj.B)) + CH.d _ 0 (α k) := by
    funext k
    funext σ
    have a1 := dlogC_eq s (fun T => v k T * e k T) σ
    have a2 := dlogC_eq s (v k) σ
    have a3 := lg_shift s hs' (v k) (e k) (hc k) (he1 k) (σ.map (homOfLE (Fin.zero_le (Fin.last 1))))
    have a4 := d_zeroC (a k) σ
    refine a1.trans (a3.trans ?_)
    rw [← a2]
    exact congrArg _ a4.symm
  have hm1 : ∀ k, dlogC Q s (fun T => (v k T : T.obj.B)) ∈ FC (sFil Q ((1 : ℕ) : ℤ)) 1 := by
    intro k
    refine mem_FC.2 fun σ => ?_
    rw [Nat.cast_one, hF.one]
    have e1 := dlogC_eq s (v k) σ
    change (show (σ.obj (Fin.last 1)).obj.B from dlogC Q s (fun T => (v k T : T.obj.B)) σ) ∈ (σ.obj (Fin.last 1)).obj.J
    rw [e1]
    exact plogK_mem _ _ (rU_sub_mem (v k) (hc k) _)
  have hd : ∀ k, CH.d _ 1 (dlogC Q s fun T => (v k T : T.obj.B)) = 0 := fun k => d_dlogC s hs' (v k) (hc k)
  have hα : ∀ k, α k ∈ FC (sFil Q ((1 : ℕ) : ℤ)) 0 := by
    intro k
    refine mem_FC.2 fun σ => ?_
    rw [Nat.cast_one, hF.one]
    exact plogK_mem _ _ (he1 k _)
  rw [key]
  exact rep_of_bd (cupList_diff hF _ α hm1 hd hα) hrep
end GlobalTheory.CompanionTheory.RepLifts
