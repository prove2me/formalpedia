-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.rep_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:29:02.689381+00:00
-- url     : https://prove2.me/submissions/f63ff411-82c1-43f9-bb51-9cdab6b46339

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDerivationExt
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinorGroupMul
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_a5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenRsLe
import Theorems.hex_d4.hex_04.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_taylor_form
import Theorems.hex_36.hex_79.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_lc_val
import Theorems.hex_71.hex_0f.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_cup_lc
import Theorems.hex_0d.hex_7a.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_form_cup
import Theorems.hex_24.hex_3f.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_lift_diff
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_CompanionTheory_CocProd_map_map
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_CompanionTheory_CocProd_prod_mem
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_congr
import Theorems.hex_cc.hex_31.Thm_GlobalTheory_CompanionTheory_CupRep_cup_rep
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (s : ℕ) {W U : X.Opens}
  (hWU : W ≤ U) {d e : ℕ}
namespace GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
theorem _root_.solution {tW : Fin d → Γ(X, W)} {tU : Fin e → Γ(X, U)} {EW : Frame (sP (KS q s {W})) d}
    {εW : Γ(X, W) ≃+* (sP (KS q s {W})).A.obj EW.D} (hW : IsLoc q s tW EW εW)
    {EU : Frame (sP (KS q s {U})) e} {εU : Γ(X, U) ≃+* (sP (KS q s {U})).A.obj EU.D} (hU : IsLoc q s tU EU εU)
    (p : Fin d → Γ(X, W) → Γ(X, W)) (hT : Taylor (sFil (KS q s {W})) EW (fun k x => εW (p k (εW.symm x))))
    (σW : ∀ T, EW.D ⟶ T) (σU : ∀ T, EU.D ⟶ T) (m : ℕ) (r : ℤ) (hr : r = m) (L : Fin m → Fin e) (z : Γ(X, U))
    (c : HQ (KS q s {W}) r (r + 1) m)
    (hc : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => EU.form σU L (εU z) (u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU))) c) :
    CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => ∑ J : Fin m → Fin d, EW.form σW J (εW (rs hWU z) * ∏ k, εW (p (J k) (rs hWU (tU (L k))))) u) c := by
  have hF : IsFil (sP (KS q s {W})) (sFil (KS q s {W})) := GlobalTheory.CompanionTheory.DPFil.isFil_sFil _
  refine GlobalTheory.CompanionTheory.CupRep.cup_rep hF EW σW hW.1 m (fun k => lc (ks_le q s hWU) EU σU (L k))
    (fun k i => εW (p i (rs hWU (tU (L k)))))
    (fun k T => (show (sP (KS q s {W})).A.obj T from
      ((sP (KS q s {U})).A.map (σU ((ObjectProperty.ιOfLE (ks_le q s hWU)).obj T))).hom (εU (tU (L k)))) -
      ((sP (KS q s {W})).A.map (σW T)).hom (εW (rs hWU (tU (L k))))) ?_ ?_ (εW (rs hWU z)) r hr c ?_
  · exact fun k T => lift_diff q s hWU hW hU σW σU _ T
  · intro k u
    have t := taylor_form hF EW hW.1 _ hT σW (εW (rs hWU (tU (L k)))) u
    simp only [RingEquiv.symm_apply_apply] at t
    have e1 : (show (sP (KS q s {W})).A.obj (u.obj (Fin.last 1)) from lc (ks_le q s hWU) EU σU (L k) u) =
        (show (sP (KS q s {W})).A.obj (u.obj (Fin.last 1)) from ((sP (KS q s {U})).A.map (σU ((ObjectProperty.ιOfLE (ks_le q s hWU)).obj (u.obj (Fin.last 1))))).hom (εU (tU (L k)))) -
        ((sP (KS q s {W})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom
          (show (sP (KS q s {W})).A.obj (u.obj 0) from ((sP (KS q s {U})).A.map (σU ((ObjectProperty.ιOfLE (ks_le q s hWU)).obj (u.obj 0)))).hom (εU (tU (L k)))) := by
      rw [lc_val]
      unfold Frame.a
      rw [hU.2.2.2.2]
      exact congrArg₂ (· - ·) rfl (GlobalTheory.CompanionTheory.CocProd.map_map _ _ _).symm
    convert t using 1
    rw [e1]
    simp only [map_sub]
    ring
  · refine rep_congr hc fun u => ?_
    subst hr
    rw [form_cup]
    have hf : ∀ k : Fin m, ((sP (KS q s {U})).A.map ((u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU)).map (homOfLE (Fin.le_last k.succ)))).hom
        (EU.a σU (L k) ((u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU)).map (homOfLE (Fin.castSucc_lt_succ (i := k)).le))) ∈
        (sFil (KS q s {W}) ((1 : ℕ) : ℤ)).S (u.obj (Fin.last m)) := fun k => by
      rw [Nat.cast_one, hF.one]
      have a : EU.a σU (L k) ((u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU)).map (homOfLE (Fin.castSucc_lt_succ (i := k)).le)) ∈
          (sP (KS q s {U})).J.S _ := EU.mem _ _ _
      exact (sP (KS q s {U})).J.map_mem ((u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU)).map (homOfLE (Fin.le_last k.succ))) a
    have hx := lift_diff q s hWU hW hU σW σU z (u.obj (Fin.last m))
    rw [← hF.one] at hx
    have h1 := GlobalTheory.CompanionTheory.CocProd.prod_mem hF _ hf (q := 1) (by simpa using hx)
    rw [← cup_lc] at h1
    rw [← mul_sub]
    simpa using h1
end GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
