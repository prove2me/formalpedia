-- Prove2me | solution 1 for GlobalTheory.StairCols.exists_mem_modulBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:44:43.454241+00:00
-- url     : https://prove2.me/submissions/46314b04-4369-42d7-ab90-fd922d673a79

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
import Definitions.hex_d6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeColumnsOffFiniteSet
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_90.hex_cc.Thm_Formalism_FourierDecayAlt_P_S6x2_pow_mem_pow
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_IdeleAA_conj_F
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SeeSaw_idV_mono
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.FinPl (latMul colMul)
open GlobalTheory.SeeSaw (idV idV_mono)
open GlobalTheory GlobalTheory.StairCols
variable {D : D7}
namespace GlobalTheory.StairCols
theorem _root_.solution {T : Type} {L : LevCh D T} (P : Places L) (sc : Consts) {v : GlobalTheory.FinPl.Pl D} (hv : v ∉ P.S0) :
    ∃ c : 𝓞 D.host.F, c ∉ v.asIdeal ∧ algebraMap (𝓞 D.host.F) (𝓞 D.host.E) c ∈ P.modulBar sc := by
  classical

  have hsep : ∀ u ∈ P.S0, ∃ c : 𝓞 D.host.F, c ∈ u.asIdeal ∧ c ∉ v.asIdeal := by
    intro u hu
    have hne : u ≠ v := fun h => hv (h ▸ hu)
    by_contra hcon
    push_neg at hcon
    apply hne
    have hle : u.asIdeal ≤ v.asIdeal := fun c hc => hcon c hc
    exact HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top hle)
  choose! f hfu hfv using hsep
  refine ⟨∏ u ∈ P.S0, f u ^ P.depth sc u, ?_, ?_⟩
  ·
    intro hmem
    obtain ⟨u, hu, hpow⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 hmem
    exact hfv u hu (v.isPrime.mem_of_pow_mem _ hpow)
  ·
    have hmod : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) (∏ u ∈ P.S0, f u ^ P.depth sc u) ∈ P.modul sc := by
      rw [map_prod]
      show _ ∈ ∏ u ∈ P.S0, (P.w u).asIdeal ^ P.depth sc u
      apply Ideal.prod_mem_prod
      intro u hu
      rw [map_pow]
      apply Ideal.pow_mem_pow
      have hover := P.w_over u hu
      have h1 : f u ∈ ((P.w u).under (𝓞 D.host.F)).asIdeal := by
        rw [hover]
        exact hfu u hu
      exact h1
    have hsm := Ideal.smul_mem_pointwise_smul D.host.conj _ _ hmod
    have hcoe : ∀ x : 𝓞 D.host.F,
        ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x : 𝓞 D.host.E) : D.host.E) = ((x : D.host.F) : D.host.E) :=
      fun _ => rfl
    have hfix : ∀ x : 𝓞 D.host.F,
        D.host.conj • algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x = algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x := by
      intro x
      apply RingOfIntegers.ext
      show D.host.conj ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x : 𝓞 D.host.E) : D.host.E) = _
      rw [hcoe x]
      exact GlobalTheory.IdeleAA.conj_F x
    rw [hfix] at hsm
    exact hsm
end GlobalTheory.StairCols
