-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.phi_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:36:53.234748+00:00
-- url     : https://prove2.me/submissions/34ebd00a-550e-4277-8b11-639d94193914

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_22.hex_8b.Thm_Formalism_L2_SG_Pf_FinXP_perpS_eq_orth
import Theorems.hex_55.hex_01.Thm_Formalism_L2_SG_Pf_FinXP_gterm_eq
import Theorems.hex_4f.hex_e9.Thm_Formalism_L2_SG_Pf_FinXP_indW_eq
import Theorems.hex_a0.hex_6c.Thm_Formalism_L2_SG_Pf_FinXP_conj_fix_mem
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_3e.hex_b9.Thm_Formalism_L2_SG_Pf_Xflag_le_X
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_df.hex_bb.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xflag_le_X
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (t : RT Y u u') (s₀ : fib Y t) : Function.Injective (phi Y t s₀) := by
  intro s s' h
  obtain ⟨hc, hg, he, hz, hl, hl', n, hn, μ, hμ, hs⟩ := cOf_spec t s₀ s
  obtain ⟨hc', hg', he', hz', hk, hk', n', hn', μ', hμ', hs'⟩ := cOf_spec t s₀ s'
  have hW := indW_eq (X.Fu u') (congrArg Subtype.val h)
  set c := cOf Y t s₀ s
  set c' := cOf Y t s₀ s'
  have hX := fix_X (X.Fu u') c he
  have hX' := fix_X (X.Fu u') c' he'
  have hN : n' * n⁻¹ ∈ NLam s₀.1.lam (lf D (X.Fu u)) := Formalism.L2.SG.Pf.nlam_mul hn' (Formalism.L2.SG.Pf.nlam_inv hn)
  have hcc : c⁻¹ * c' ∈ NLam s₀.1.lam' (lf D (X.Fu u')) := by
    have hXi : ∀ x ∈ (X.Fu u').X, c⁻¹ x = x := fun x hx => by
      show c.symm x = x
      rw [LinearEquiv.symm_apply_eq]; exact (hX x hx).symm
    refine ⟨⟨(Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hc) hc', ?_⟩,
      fun j x hx => ?_, fun x hx => ?_⟩
    · rw [Formalism.L2.SG.Pf.gmap_mul, hg', Formalism.L2.SG.Pf.gmap_inv hg]
    · have hxX : x ∈ (X.Fu u').X := Formalism.L2.SG.Pf.Xflag_le_X (lf D (X.Fu u')) _ hx
      rw [Formalism.L2.SG.Pf.le_mul_app, hX' x hxX, hXi x hxX, sub_self]
      exact zero_mem _
    · have hxp : x ∈ perpS (VS D) (X.Fu u').X := by rw [perpS_eq_orth]; exact hx
      have h1 := hW x hxp
      have : (c⁻¹ * c') x - x = c⁻¹ (-(c x - c' x)) := by
        rw [Formalism.L2.SG.Pf.le_mul_app, map_neg, map_sub]
        show c.symm (c' x) - x = -(c.symm (c x) - c.symm (c' x))
        rw [LinearEquiv.symm_apply_apply]; abel
      rw [this, hXi _ (neg_mem h1)]; exact neg_mem h1
  have hN' : c⁻¹ * (μ⁻¹ * μ') * c * (c⁻¹ * c') ∈ NLam s₀.1.lam' (lf D (X.Fu u')) :=
    Formalism.L2.SG.Pf.nlam_mul (conj_fix_mem hc hg hX (Formalism.L2.SG.Pf.nlam_mul (Formalism.L2.SG.Pf.nlam_inv hμ) hμ')) hcc
  apply Subtype.ext
  refine gterm_eq (hl.trans hk.symm) (hl'.trans hk'.symm) ⟨n' * n⁻¹, hl ▸ hN, c⁻¹ * (μ⁻¹ * μ') * c * (c⁻¹ * c'),
    hl' ▸ hN', ?_⟩
  rw [hs, hs']
  group
end Formalism.L2.SG.Pf.FinXP
