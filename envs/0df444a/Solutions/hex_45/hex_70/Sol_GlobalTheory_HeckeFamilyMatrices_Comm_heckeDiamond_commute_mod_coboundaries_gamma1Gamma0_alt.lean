-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Comm.heckeDiamond_commute_mod_coboundaries_gamma1Gamma0_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:18:35.149954+00:00
-- url     : https://prove2.me/submissions/c3344d92-8912-4cbb-85b8-ec60c6c706b2

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_bd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraConjCocyclesCoboundariesPeriodSmul
import Definitions.hex_90.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariant
import Definitions.hex_e5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraDecompositionCocycleStatement
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularForm
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorPreservesModularFormGamma1InterGamma0
import Definitions.hex_c9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGam
import Definitions.hex_e2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTCoeffFormulaCommDistinctPrimes
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRangeMulEq
import Definitions.hex_0f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCompMul
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDiamondCommuteModCoboundariesGamma1Gamma0
import Theorems.hex_32.hex_52.Thm_GlobalTheory_HeckeFamilyMatrices_Comm_isDia_mul
import Theorems.hex_4b.hex_4f.Thm_GlobalTheory_HeckeFamilyMatrices_Comm_gamma_le_lev
import Theorems.hex_e5.hex_aa.Thm_GlobalTheory_HeckeFamilyMatrices_Comm_comm_of_decomp
import Theorems.hex_dc.hex_a0.Thm_GlobalTheory_HeckeFamilyMatrices_Comm_per_comm
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_CosetEval_evHom_apply
import Theorems.hex_1a.hex_ca.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_dcReps_level
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_53.hex_70.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_period_map_equivariant
import Theorems.hex_ad.hex_d5.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_hk_cocycle_coboundary_conj
import Theorems.hex_ac.hex_00.Thm_GlobalTheory_Hk_dia_modularForm
import Theorems.hex_0d.hex_4a.Thm_GlobalTheory_Hk_dia_mul
import Theorems.hex_aa.hex_16.Thm_GlobalTheory_Hk_heckeT_comm
import Theorems.hex_e9.hex_14.Thm_GlobalTheory_Hk_heckeT_dia_comm
import Theorems.hex_3c.hex_8d.Thm_GlobalTheory_Hk_heckeT_modularForm
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_Hk_isDia_mul
import Theorems.hex_89.hex_92.Thm_GlobalTheory_Hk_uOp_dia_comm
import Theorems.hex_4f.hex_a4.Thm_GlobalTheory_Hk_uOp_heckeT_comm
import Theorems.hex_91.hex_7e.Thm_GlobalTheory_Hk_uOp_modularForm
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
import Theorems.hex_54.hex_cf.Thm_GlobalTheory_SlashUpperTriangularMatrices_bridge
import Theorems.hex_79.hex_b5.Thm_GlobalTheory_T_exists_eichlerShimura_decomposition_cocycle
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CosetEval.evHom_apply
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Comm
open CongruenceSubgroup
namespace GlobalTheory.HeckeFamilyMatrices.Comm
theorem _root_.solution : ∀ (N l k : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → Odd k →
  ∀ (q q' : ℕ) (σ σ' τ τ' : SL(2, ℤ)) (d d' : ZMod N), q.Prime → ¬ q ∣ N * l → q'.Prime → ¬ q' ∣ N * l →
   IsDiam N l (q : ZMod N) σ → IsDiam N l (q' : ZMod N) σ' → IsDiam N l d τ → IsDiam N l d' τ' →
   ∀ z ∈ Z1 (Lev N l) (k - 2),
    TqZ (Lev N l) (k - 2) q σ (TqZ (Lev N l) (k - 2) q' σ' z) - TqZ (Lev N l) (k - 2) q' σ' (TqZ (Lev N l) (k - 2) q σ z) ∈ B1 (Lev N l) (k - 2) ∧
    TqZ (Lev N l) (k - 2) q σ (UlZ (Lev N l) (k - 2) l z) - UlZ (Lev N l) (k - 2) l (TqZ (Lev N l) (k - 2) q σ z) ∈ B1 (Lev N l) (k - 2) ∧
    TqZ (Lev N l) (k - 2) q σ (DdZ (Lev N l) (k - 2) τ z) - DdZ (Lev N l) (k - 2) τ (TqZ (Lev N l) (k - 2) q σ z) ∈ B1 (Lev N l) (k - 2) ∧
    UlZ (Lev N l) (k - 2) l (DdZ (Lev N l) (k - 2) τ z) - DdZ (Lev N l) (k - 2) τ (UlZ (Lev N l) (k - 2) l z) ∈ B1 (Lev N l) (k - 2) ∧
    DdZ (Lev N l) (k - 2) τ (DdZ (Lev N l) (k - 2) τ' z) - DdZ (Lev N l) (k - 2) τ' (DdZ (Lev N l) (k - 2) τ z) ∈ B1 (Lev N l) (k - 2) := by
  intro N l k hN hl hlN hk hodd q q' σ σ' τ τ' d d' hq hqNl hq' hq'Nl hσ hσ' hτ hτ' z hz
  have hN0 : 0 < N := by omega
  have hl0 : 0 < l := hl.pos
  obtain ⟨bUl, bDd, bTq, bDia, -⟩ := GlobalTheory.SlashUpperTriangularMatrices.bridge
  obtain ⟨rT, rU, rD⟩ := GlobalTheory.HeckeFamilyMatrices.CosetReps.dcReps_level N l hN hl hlN
  have eqv := fun f => GlobalTheory.HeckeFamilyMatrices.HeckeEqv.period_map_equivariant N l k hN hl hlN hk f

  have opT : ∀ (q : ℕ) (σ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → IsDiam N l (q : ZMod N) σ →
      GlobalTheory.Hk.IsDia N l q σ ∧
      (∀ z ∈ B1 (Lev N l) (k - 2), TqZ (Lev N l) (k - 2) q σ z ∈ B1 (Lev N l) (k - 2)) ∧
      (∀ z, cj (TqZ (Lev N l) (k - 2) q σ z) = TqZ (Lev N l) (k - 2) q σ (cj z)) ∧
      (∀ f : ModularForm (Lev N l) (k : ℤ), ∃ g : ModularForm (Lev N l) (k : ℤ),
        ⇑g = TqF (k : ℤ) q σ ⇑f) ∧
      (∀ f : ModularForm (Lev N l) (k : ℤ),
        per (Lev N l) (k - 2) (TqF (k : ℤ) q σ ⇑f) - TqZ (Lev N l) (k - 2) q σ (per (Lev N l) (k - 2) ⇑f)
          ∈ B1 (Lev N l) (k - 2)) := by
    intro q σ hq hqn hs
    have dq : GlobalTheory.Hk.IsDia N l q σ := (bDia N l q σ).1 (by rwa [Int.cast_natCast])
    have H := GlobalTheory.HeckeFamilyMatrices.HkC.hk_cocycle_coboundary_conj (Lev N l) (k - 2) (Fin (q + 1)) (dg 1 q) (tqFam q σ)
      (by simp [dg, Matrix.det_fin_two, hq.pos]) (rT q σ hq hqn hs)
    refine ⟨dq, H.2.1, H.2.2, fun f => ?_, fun f => (eqv f).1 q σ hq hqn hs⟩
    obtain ⟨g, hg⟩ := GlobalTheory.Hk.heckeT_modularForm N l q k σ hN0 hq hqn dq f
    exact ⟨g, hg.trans (bTq _ _ _ _ hq.pos).symm⟩

  have opU :
      (∀ z ∈ B1 (Lev N l) (k - 2), UlZ (Lev N l) (k - 2) l z ∈ B1 (Lev N l) (k - 2)) ∧
      (∀ z, cj (UlZ (Lev N l) (k - 2) l z) = UlZ (Lev N l) (k - 2) l (cj z)) ∧
      (∀ f : ModularForm (Lev N l) (k : ℤ), ∃ g : ModularForm (Lev N l) (k : ℤ),
        ⇑g = UlF (k : ℤ) l ⇑f) ∧
      (∀ f : ModularForm (Lev N l) (k : ℤ),
        per (Lev N l) (k - 2) (UlF (k : ℤ) l ⇑f) - UlZ (Lev N l) (k - 2) l (per (Lev N l) (k - 2) ⇑f)
          ∈ B1 (Lev N l) (k - 2)) := by
    have H := GlobalTheory.HeckeFamilyMatrices.HkC.hk_cocycle_coboundary_conj (Lev N l) (k - 2) (Fin l) (dg 1 l) (ulFam l)
      (by simp [dg, Matrix.det_fin_two, hl.pos]) rU
    refine ⟨H.2.1, H.2.2, fun f => ?_, fun f => (eqv f).2.1⟩
    obtain ⟨g, hg⟩ := GlobalTheory.Hk.uOp_modularForm N l l k hN0 hl0 hl (dvd_mul_left l N) f
    exact ⟨g, hg.trans (bUl _ _ _ hl0).symm⟩

  have opD : ∀ (d : ZMod N) (τ : SL(2, ℤ)), IsDiam N l d τ →
      GlobalTheory.Hk.IsDia N l (mat τ 1 1) τ ∧
      (∀ z ∈ B1 (Lev N l) (k - 2), DdZ (Lev N l) (k - 2) τ z ∈ B1 (Lev N l) (k - 2)) ∧
      (∀ z, cj (DdZ (Lev N l) (k - 2) τ z) = DdZ (Lev N l) (k - 2) τ (cj z)) ∧
      (∀ f : ModularForm (Lev N l) (k : ℤ), ∃ g : ModularForm (Lev N l) (k : ℤ),
        ⇑g = DdF (k : ℤ) τ ⇑f) ∧
      (∀ f : ModularForm (Lev N l) (k : ℤ),
        per (Lev N l) (k - 2) (DdF (k : ℤ) τ ⇑f) - DdZ (Lev N l) (k - 2) τ (per (Lev N l) (k - 2) ⇑f)
          ∈ B1 (Lev N l) (k - 2)) := by
    intro d τ hs
    have dτ : GlobalTheory.Hk.IsDia N l (mat τ 1 1) τ := (bDia N l (mat τ 1 1) τ).1 ⟨hs.1, rfl⟩
    have H := GlobalTheory.HeckeFamilyMatrices.HkC.hk_cocycle_coboundary_conj (Lev N l) (k - 2) Unit (mat τ) (fun _ => mat τ)
      (by simp [mat]) (rD d τ hs)
    refine ⟨dτ, H.2.1, H.2.2, fun f => ?_, fun f => (eqv f).2.2 d τ hs⟩
    obtain ⟨g, hg⟩ := GlobalTheory.Hk.dia_modularForm N l k (mat τ 1 1) τ hN0 dτ f
    exact ⟨g, hg.trans (bDd _ _ _).symm⟩

  obtain ⟨f, h, hES⟩ := GlobalTheory.T.exists_eichlerShimura_decomposition_cocycle N (N * l) (Lev N l) k hN (Nat.mul_pos hN0 hl0)
    (gamma_le_lev N l) inf_le_left hodd hk z hz
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ B1 (Lev N l) (k - 2),
      z = per (Lev N l) (k - 2) ⇑f + cj (per (Lev N l) (k - 2) ⇑h) + b :=
    ⟨_, hES, by abel⟩
  have hh : ∃ g : ModularForm (Lev N l) (k : ℤ), ⇑g = ⇑h := ⟨ModularFormClass.modularForm h, rfl⟩
  obtain ⟨hm, hhm⟩ := hh
  have pair : ∀ (A B : Module.End ℂ (Lev N l → ℂ[X])) (FA FB : (ℍ → ℂ) → ℍ → ℂ),
      (∀ z ∈ B1 (Lev N l) (k - 2), A z ∈ B1 (Lev N l) (k - 2)) ∧
        (∀ z, cj (A z) = A (cj z)) ∧
        (∀ f : ModularForm (Lev N l) (k : ℤ), ∃ g : ModularForm (Lev N l) (k : ℤ), ⇑g = FA ⇑f) ∧
        (∀ f : ModularForm (Lev N l) (k : ℤ),
          per (Lev N l) (k - 2) (FA ⇑f) - A (per (Lev N l) (k - 2) ⇑f) ∈ B1 (Lev N l) (k - 2)) →
      (∀ z ∈ B1 (Lev N l) (k - 2), B z ∈ B1 (Lev N l) (k - 2)) ∧
        (∀ z, cj (B z) = B (cj z)) ∧
        (∀ f : ModularForm (Lev N l) (k : ℤ), ∃ g : ModularForm (Lev N l) (k : ℤ), ⇑g = FB ⇑f) ∧
        (∀ f : ModularForm (Lev N l) (k : ℤ),
          per (Lev N l) (k - 2) (FB ⇑f) - B (per (Lev N l) (k - 2) ⇑f) ∈ B1 (Lev N l) (k - 2)) →
      (∀ f : ModularForm (Lev N l) (k : ℤ), FA (FB ⇑f) = FB (FA ⇑f)) →
      A (B (per (Lev N l) (k - 2) ⇑f + cj (per (Lev N l) (k - 2) ⇑h) + b)) -
        B (A (per (Lev N l) (k - 2) ⇑f + cj (per (Lev N l) (k - 2) ⇑h) + b)) ∈ B1 (Lev N l) (k - 2) := by
    rintro A B FA FB ⟨hA, hAc, mA, eA⟩ ⟨hB, hBc, mB, eB⟩ hc
    have hy := per_comm A B FA FB hA hB mA mB eA eB hc hm
    rw [hhm] at hy
    exact comm_of_decomp A B hA hB hAc hBc _ _ b (per_comm A B FA FB hA hB mA mB eA eB hc f) hy hb

  have eT : ∀ (q : ℕ) (σ : SL(2, ℤ)), 0 < q → ∀ g, TqF (k : ℤ) q σ g = GlobalTheory.Hk.heckeT k q σ g :=
    fun q σ hq g => bTq _ q σ g hq
  have eU : ∀ g, UlF (k : ℤ) l g = GlobalTheory.Hk.uOp l g := fun g => bUl _ l g hl0
  have eD : ∀ (τ : SL(2, ℤ)) g, DdF (k : ℤ) τ g = GlobalTheory.Hk.dia k τ g := fun τ g => bDd _ τ g
  obtain ⟨dq, oTq⟩ := opT q σ hq hqNl hσ
  obtain ⟨dq', oTq'⟩ := opT q' σ' hq' hq'Nl hσ'
  obtain ⟨dτ, oDτ⟩ := opD d τ hτ
  obtain ⟨dτ', oDτ'⟩ := opD d' τ' hτ'
  refine ⟨pair _ _ _ _ oTq oTq' ?_, pair _ _ _ _ oTq opU ?_, pair _ _ _ _ oTq oDτ ?_,
    pair _ _ _ _ opU oDτ ?_, pair _ _ _ _ oDτ oDτ' ?_⟩
  · intro f
    simp only [eT q σ hq.pos, eT q' σ' hq'.pos]
    exact GlobalTheory.Hk.heckeT_comm N l q q' k σ σ' hN0 hq hq' hqNl hq'Nl dq dq' f
  · intro f
    simp only [eT q σ hq.pos, eU]
    exact (GlobalTheory.Hk.uOp_heckeT_comm N l l q k σ hN0 hl0 hl (dvd_mul_left l N) hq hqNl dq f).symm
  · intro f
    simp only [eT q σ hq.pos, eD]
    exact GlobalTheory.Hk.heckeT_dia_comm N l q k (mat τ 1 1) σ τ hN0 hq hqNl dq dτ f
  · intro f
    simp only [eU, eD]
    exact GlobalTheory.Hk.uOp_dia_comm N l l k (mat τ 1 1) τ hN0 hl0 hl (dvd_mul_left l N) dτ f
  · intro f
    simp only [eD]
    exact (GlobalTheory.Hk.dia_mul N l k _ _ τ' τ (τ' * τ) hN0 dτ' dτ (isDia_mul dτ' dτ) f).trans
      (GlobalTheory.Hk.dia_mul N l k _ _ τ τ' (τ' * τ) hN0 dτ dτ'
        (by rw [mul_comm (mat τ 1 1)]; exact isDia_mul dτ' dτ) f).symm
end GlobalTheory.HeckeFamilyMatrices.Comm
