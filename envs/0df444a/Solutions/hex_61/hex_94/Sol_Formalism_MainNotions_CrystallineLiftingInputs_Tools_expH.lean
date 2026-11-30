-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.expH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:00.974903+00:00
-- url     : https://prove2.me/submissions/fa162c56-1b30-4632-a40e-27dddb199795

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Theorems.hex_f6.hex_af.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_levB_smul
import Theorems.hex_94.hex_5e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_levB_sub
import Theorems.hex_da.hex_c5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_laurentBounded_zero_of_trivial_twist
import Theorems.hex_88.hex_66.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_levB__1_6da1ea169478
import Theorems.hex_ac.hex_6b.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_cc_lev__1_7fd0b80f3ad5
import Theorems.hex_96.hex_18.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_LB_smulS_X
import Theorems.hex_43.hex_66.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_smulSeries_apply_zero
import Theorems.hex_08.hex_f6.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_lev___dvd_e7860fafde0f
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW}
    {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai} {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA}
    {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
open Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.SatW
variable (C : CmpTie W E ιdR p1 tS zS)
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hR : RingA W) (hinj : Function.Injective (algebraMap O LL))
    (hχ : ∀ N : ℕ, 0 < N → (((W.χΓ W.gam) ^ N : Oˣ) : O) ≠ 1)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {T : LocLat G Qp LL O} (h4 : Formalism.MainNotions.DeltaInvariantLattices.p4 W Pt T)
    (hT : IsCrys PD T.ρ) (i : ZMod n) (K : ℕ) (w : W.DD T) (hw : w ∈ W.N T)
    (hDL : (letE i : LetA O n) • w = w) (cc : ℕ → W.DD T) (hc0 : cc 0 = 0) (hcc : ∀ y, cc y ∈ W.N T)
    (J : ℕ) (e : ℕ → ℕ) (h : W.DD T)
    (hh : h = ((PD.p : ℕ) : LetA O n) ^ J • w -
      ∑ y ∈ Finset.range K, ((PD.p : ℕ) : LetA O n) ^ (J - e y) • (W.π₀ ^ y • cc y))
    (hhN : h ∈ W.N T) (ν : W.DD T) (hν : ν ∈ W.N T) (hγh : W.γ T h - h = W.π₀ ^ K • ν) :
    LB 0 (C.levB T i 1 ⟨h, hhN⟩) ∧
      (∀ k : ℤ, 0 < k → k < ((PD.p - 1) * K : ℕ) → C.levB T i 1 ⟨h, hhN⟩ k = 0) ∧
      C.levB T i 1 ⟨h, hhN⟩ 0 = (PD.p : LL) ^ J • W.cmp T ⟨w, hw⟩ := by
  have hs : W.s = 1 := hA.2.1
  refine ⟨laurentBounded_zero_of_trivial_twist C hs h4 i _, fun k hk0 hkK => ?_, ?_⟩
  · have hγN : W.γD T W.gam h ∈ W.N T := W.N_Γ T _ h hhN
    have hsub : (⟨W.γD T W.gam h, hγN⟩ : ↥(W.N T)) - ⟨h, hhN⟩ = W.π₀ ^ K • (⟨ν, hν⟩ : ↥(W.N T)) :=
      Subtype.ext hγh
    have e2 := congrFun (congrArg (C.levB T i 1) hsub) k
    rw [levB_sub, levB_smul, Pi.sub_apply, levB_γ1 C hs hT i ⟨h, hhN⟩ hγN] at e2
    obtain ⟨g, hg⟩ := levπ₀_dvd hR i
    have hz : smulS (W.lev i 1 (W.π₀ ^ K)) (C.levB T i 1 ⟨ν, hν⟩) k = 0 := by
      rw [map_pow, hg, mul_pow, ← pow_mul]
      exact LB_smulS_X (laurentBounded_zero_of_trivial_twist C hs h4 i _) _ _ k (by push_cast at hkK ⊢; omega)
    rw [hz, ← one_smul LL (C.levB T i 1 ⟨h, hhN⟩ k), smul_smul, mul_one, ← sub_smul] at e2
    rcases smul_eq_zero.1 e2 with h1 | h1
    · exfalso
      have hk' : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk0.le).symm
      rw [hk', zpow_natCast, ← map_pow, sub_eq_zero] at h1
      apply hχ k.toNat (by omega)
      apply hinj
      rw [Units.val_pow_eq_pow_val, h1, map_one]
    · exact h1
  · have hhsub : (⟨h, hhN⟩ : ↥(W.N T)) = ((PD.p : ℕ) : LetA O n) ^ J • (⟨w, hw⟩ : ↥(W.N T)) -
        ∑ y ∈ Finset.range K, (((PD.p : ℕ) : LetA O n) ^ (J - e y) * W.π₀ ^ y) •
          (⟨cc y, hcc y⟩ : ↥(W.N T)) := by
      apply Subtype.ext
      simp only [hh, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum, smul_smul]
    rw [hhsub, levB_sub, map_sum, Pi.sub_apply, Finset.sum_apply, levB_smul,
      smulSeries_apply_zero (laurentBounded_zero_of_trivial_twist C hs h4 i _)]
    have h0 : ∀ y ∈ Finset.range K, C.levB T i 1 ((((PD.p : ℕ) : LetA O n) ^ (J - e y) * W.π₀ ^ y) •
        (⟨cc y, hcc y⟩ : ↥(W.N T))) 0 = 0 := by
      intro y _
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · have : (⟨cc 0, hcc 0⟩ : ↥(W.N T)) = 0 := Subtype.ext hc0
        rw [this, smul_zero, map_zero, Pi.zero_apply]
      · rw [levB_smul, smulSeries_apply_zero (laurentBounded_zero_of_trivial_twist C hs h4 i _), map_mul, map_mul, map_pow (W.lev i 1) W.π₀ y,
          map_pow PowerSeries.constantCoeff, cc_levπ₀1 hR PD.hp.two_le, zero_pow (by omega), mul_zero,
          zero_smul]
    rw [Finset.sum_eq_zero h0, sub_zero, map_pow, map_pow, map_natCast]
    have hlet : (letE i : LetA O n) • (⟨w, hw⟩ : ↥(W.N T)) = ⟨w, hw⟩ := Subtype.ext hDL
    rw [← C.cmp_eq T hT i, hlet]
    simp
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
