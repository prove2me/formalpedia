-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDiscN.exists_fixed_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:57:22.814707+00:00
-- url     : https://prove2.me/submissions/5ccc508a-d555-4762-9687-1b483c9f52ee

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_CNorm_mem_fix
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix
import Theorems.hex_72.hex_2c.Thm_GlobalTheory_CuspRep_LocSph_comm_locGL
import Theorems.hex_50.hex_57.Thm_GlobalTheory_CuspRep_LocUniq_comm_locGL
import Theorems.hex_42.hex_40.Thm_GlobalTheory_DiscLocEx_eq_bot_of_fixedD
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_94.hex_09.Thm_GlobalTheory_FockEmbExp_smul_mem
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.CompanionTheory.FinDiscN
theorem _root_.solution {V : Submodule ℂ (Sm E N)} (hV : IsDiscrete V) (W : Submodule ℂ (Kinf E N → ℂ))
    (w : HeightOneSpectrum (𝓞 E)) {K : Subgroup (GL (Fin N) (w.adicCompletion E))}
    (hK : IsCompact (K : Set (GL (Fin N) (w.adicCompletion E))))
    {x : V} (hx0 : x ≠ 0) (hx : x ∈ fixed (locRepD hV.stable w) K)
    (C : Set (GL (Fin N) (Af E))) (hC : ∀ c ∈ C, GeneralLinearGroup.map (pLoc E w) c = 1)
    {ψ : Sm E N} (hψ : ψ ∈ V) (h0 : ψ ≠ 0) (ht : TypeW W ψ) (hc : ∀ c ∈ C, finRep E N c ψ = ψ) :
    ∃ ψ' ∈ V, ψ' ≠ 0 ∧ TypeW W ψ' ∧ (∀ c ∈ C, finRep E N c ψ' = ψ') ∧
      ∀ k ∈ K, finRep E N (locGL E N w k) ψ' = ψ' := by
  let X : Submodule ℂ V :=
    { carrier := {y | TypeW W y.1 ∧ ∀ c ∈ C, finRep E N c y.1 = y.1}
      add_mem' := fun {a b} ha hb => ⟨fun g => W.add_mem (ha.1 g) (hb.1 g), fun c h => by
        rw [Submodule.coe_add, map_add, ha.2 c h, hb.2 c h]⟩
      zero_mem' := ⟨fun g => W.zero_mem, fun c _ => map_zero _⟩
      smul_mem' := fun r a ha => ⟨fun g => W.smul_mem r (ha.1 g), fun c h => by
        rw [Submodule.coe_smul, map_smul, ha.2 c h]⟩ }
  have hX : ∀ g, ∀ v ∈ X, locRepD hV.stable w g v ∈ X := by
    intro g v hv
    refine ⟨fun y => ?_, fun c h => ?_⟩
    · convert hv.1 (y * finGL E N (locGL E N w g)) using 2 with k
      change v.1.1 (y * infGL E N _ * finGL E N _) = v.1.1 (y * finGL E N _ * infGL E N _)
      rw [mul_assoc, mul_assoc, infGL_comm]
    · change finRep E N c (finRep E N (locGL E N w g) v.1) = finRep E N (locGL E N w g) v.1
      rw [← Module.End.mul_apply, ← map_mul, GlobalTheory.CuspRep.LocUniq.comm_locGL w (hC c h), map_mul,
        Module.End.mul_apply, hv.2 c h]
  have hne : X ⊓ fixed (locRepD hV.stable w) K ≠ ⊥ := fun hb => by
    have h2 := eq_bot_of_fixedD hV w hK hx0 hx X hX hb
    have h3 : (⟨ψ, hψ⟩ : V) ∈ X := ⟨ht, hc⟩
    rw [h2] at h3
    exact h0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h3))
  obtain ⟨y, ⟨hy1, hy2⟩, hy0⟩ := (Submodule.ne_bot_iff _).1 hne
  exact ⟨y.1, y.2, fun e => hy0 (Subtype.ext e), hy1.1, hy1.2, fun k hk =>
    congrArg Subtype.val (mem_fix.1 hy2 k hk)⟩
end GlobalTheory.CompanionTheory.FinDiscN
