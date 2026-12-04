-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunGlue.Glue.kun_iff_mv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:16:24.331975+00:00
-- url     : https://prove2.me/submissions/78269594-e567-483e-af57-0f410d08c217

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_64.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorDirectSumBasisEquivStatement
import Definitions.hex_d6.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftSumDifferentialCompatStatement
import Definitions.hex_b3.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingRestrictionNatural
import Theorems.hex_74.hex_25.Thm_GlobalTheory_CompanionTheory_KunGlue_Glue_rep_cls
import Theorems.hex_75.hex_e2.Thm_GlobalTheory_CompanionTheory_KunGlue_Glue_reidx
import Theorems.hex_3c.hex_20.Thm_GlobalTheory_CompanionTheory_KunGlue_Glue_sec_bas
import Theorems.hex_24.hex_09.Thm_GlobalTheory_CompanionTheory_KunGlue_Glue_prodR_apply
import Theorems.hex_82.hex_f7.Thm_GlobalTheory_CompanionTheory_KunGlue_Glue_prodR_cls
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_6c.hex_d4.Thm_GlobalTheory_T_tensor_direct_sum_basis_equiv
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.Glue
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.KunGlue.Glue
theorem _root_.solution {P Q T : ℕ → Cx.{1} K} (pr : ∀ {a a' c : ℕ}, a + a' = c → CxPairing (P a) (Q a') (T c)) (c n : ℕ) :
    KunC pr c n ↔ MvC (I := Tup P c) (fun u => u.i) (fun u => Q u.a') (T c) (fun u {m n} h => gmap pr c u h) n := by
  classical
  obtain ⟨e₁, he₁⟩ := GlobalTheory.T.tensor_direct_sum_basis_equiv (K := K) (J := Idx c n) (fun t => (P t.a).H t.i) (fun t => (Q t.a').H t.j)
    (fun t => Bi (P t.a) t.i) (fun t => bas (P t.a) t.i)
  obtain ⟨r, hr⟩ := reidx (K := K) (tupEquiv P c n) (fun u : (Σ t : Idx c n, Bi (P t.a) t.i) => (Q u.1.a').H u.1.j)
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(r.trans e₁.symm).trans e, ?_⟩
    rintro ⟨⟨⟨a, a', ha, i, β⟩, m⟩, h⟩ x hx hz
    have h' : i + m = n := by simpa [add_comm] using h
    have step := he ⟨a, i, a', m, ha, h'⟩ (rep (P a) i β).1 x (rep (P a) i β).2 hx hz
    have e1 := he₁ ⟨a, i, a', m, ha, h'⟩ β ((Q a').cls x hx)
    have r1 := hr ⟨(⟨a, a', ha, i, β⟩, m), h⟩ ((Q a').cls x hx)
    simp only [LinearEquiv.trans_apply]
    refine Eq.trans ?_ step
    refine congrArg e ?_
    rw [rep_cls]
    refine Eq.trans (congrArg e₁.symm r1) ?_
    exact (LinearEquiv.symm_apply_eq _).2 e1.symm
  · rintro ⟨E, hE⟩
    refine ⟨(e₁.trans r.symm).trans E, ?_⟩
    rintro ⟨a, i, a', j, ha, h⟩ x y hx hy hz
    have h' : j + i = n := by omega
    let L : (P a).H i →ₗ[K] (T c).H n :=
      ((E.toLinearMap.comp r.symm.toLinearMap).comp e₁.toLinearMap).comp
        ((DirectSum.lof K _ (fun t : Idx c n => (P t.a).H t.i ⊗[K] (Q t.a').H t.j) ⟨a, i, a', j, ha, h⟩).comp
          ((TensorProduct.mk K _ _).flip ((Q a').cls y hy)))
    have hL : L = prodR (pr ha) h y hy := by
      refine (bas (P a) i).ext fun β => ?_
      have e1 := he₁ ⟨a, i, a', j, ha, h⟩ β ((Q a').cls y hy)
      have r1 := hr ⟨(⟨a, a', ha, i, β⟩, j), h'⟩ ((Q a').cls y hy)
      have hz' := mu_closed (pr ha) h _ y (rep (P a) i β).2 hy
      have E1 := hE ⟨(⟨a, a', ha, i, β⟩, j), h'⟩ y hy hz'
      have r2 := (LinearEquiv.symm_apply_eq r).2 r1.symm
      have hLb : L (bas (P a) i β) = E (r.symm (e₁ (DirectSum.lof K _ (fun t : Idx c n => (P t.a).H t.i ⊗[K] (Q t.a').H t.j)
          ⟨a, i, a', j, ha, h⟩ (bas (P a) i β ⊗ₜ (Q a').cls y hy)))) := rfl
      rw [hLb, e1]
      refine Eq.trans (congrArg E r2) (Eq.trans E1 ?_)
      rw [prodR_apply]
      simp only [sec_bas]
      rfl
    have := LinearMap.congr_fun hL ((P a).cls x hx)
    rw [prodR_cls (pr ha) h x hx y hy hz] at this
    exact this
end GlobalTheory.CompanionTheory.KunGlue.Glue
