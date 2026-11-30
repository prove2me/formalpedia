-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.tOp_isKTypeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:03.818976+00:00
-- url     : https://prove2.me/submissions/74ec8eb1-eb1e-4ace-9d66-6ee8c9478af9

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
import Theorems.hex_4e.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tsubVal_mem
import Theorems.hex_19.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tOp_apply
import Theorems.hex_a6.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cdom_lowWt
import Theorems.hex_0a.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_compactLoweringSpan_kStable
import Theorems.hex_16.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_diagAction_commutator
import Theorems.hex_4f.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_diagE_mem_of_wK
import Theorems.hex_14.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_diagE_wt_of_wK
import Theorems.hex_64.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kLow_wt_eq_lowWt
import Theorems.hex_03.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorForm_diagAction_adjoint
import Theorems.hex_dd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_diag_wt
import Theorems.hex_f9.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_bwt_diag_mem_Kset
import Theorems.hex_ca.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_cpT_cmT_isCAR
import Theorems.hex_f6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_eT_commutesCAR
import Theorems.hex_14.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_eT_isGlRep
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_95.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_le
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_self_mem_kLowSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable (hD : IsDerivedOn ε σ D E) {S : Submodule ℂ (TensorProduct ℂ D (Fock n))} [FiniteDimensional ℂ S]
  (hSK : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ S, wK hD hk y ∈ S)
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {γ : Fin n → ℝ}
    (hS : IsKIrrHW ε (diagE ε (eT E) cpT cmT) γ S) :
    Formalism.MainNotions.S.IsKTypeOf ε (tOp hD hSK) γ ⊤ := by
  classical
  have hE : IsGlRep E := hD.glRep
  have hU : IsInfUnitary ε E := isInfUnitary_of_isDerivedOn hσ hD
  have hKA : Formalism.REAL.KRel ε (diagE ε (eT E) cpT cmT) :=
    fun a b c d hab hcd => diagAction_commutator (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε a b c d hab hcd
  obtain ⟨_, hSs, hirr, w, hwS, hw0, hwK⟩ := hS
  have hSeq : kLowSpan ε (diagE ε (eT E) cpT cmT) w = S := by
    have hle := kLowSpan_le hSs hwS
    rcases hirr _ hle (compactLoweringSpan_kStable hKA hwK) with h | h
    · exfalso
      apply hw0
      have := self_mem_kLowSpan (ε := ε) (E := diagE ε (eT E) cpT cmT) w
      rw [h, Submodule.mem_bot] at this
      exact this
    · exact h
  refine ⟨inferInstance, fun g _ v _ => Submodule.mem_top, ?_, ?_, ?_⟩
  · intro S'' _ hK''
    let P : Submodule ℂ (TensorProduct ℂ D (Fock n)) := S''.map (tsubVal S)
    have hPS : P ≤ S := by
      rintro _ ⟨x, _, rfl⟩
      exact tsubVal_mem x
    have hPfd : FiniteDimensional ℂ P := Module.Finite.map S'' (tsubVal S)
    have hPK : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ P, wK hD hk y ∈ P := by
      rintro k hk _ ⟨x, hx, rfl⟩
      exact ⟨tOp hD hSK k x, hK'' k hk x hx, tOp_apply hD hSK hk x⟩
    have hPs : IsKStableSub ε (diagE ε (eT E) cpT cmT) P := fun a b hab y hy =>
      diagE_mem_of_wK hσ hD P hPfd hPK hab hy
    rcases hirr P hPS hPs with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : tsubVal S x ∈ P := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [Submodule.mem_bot]
      exact tsubVal_injective (this.trans (map_zero _).symm)
    · right
      rw [eq_top_iff]
      intro x _
      have hxP : tsubVal S x ∈ P := by
        rw [h]
        exact tsubVal_mem x
      obtain ⟨x', hx', hxx⟩ := hxP
      exact (tsubVal_injective hxx) ▸ hx'
  · refine ⟨(show TSub S from ⟨w, hwS⟩), Submodule.mem_top, ?_, ?_⟩
    · intro h
      apply hw0
      have := congrArg (tsubVal S) h
      rwa [map_zero] at this
    · intro θ _
      apply tsubVal_injective
      rw [tOp_apply hD hSK (diag_mem_Kset' ε θ), map_smul]
      exact wK_diag_wt hσ hD hwK.1 θ
  · intro μ v _ hv0 hwt
    have hy : ∀ θ : Fin n → ℝ, wK hD (diag_mem_Kset' ε θ) (tsubVal S v) =
        Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • tsubVal S v := by
      intro θ
      rw [← tOp_apply hD hSK (diag_mem_Kset' ε θ), hwt θ (bwt_diag_mem_Kset ε θ), map_smul]
    have hμ := diagE_wt_of_wK hσ hD hy
    have hvS : tsubVal S v ∈ kLowSpan ε (diagE ε (eT E) cpT cmT) w := hSeq ▸ tsubVal_mem v
    have hv0' : tsubVal S v ≠ 0 := fun h => hv0 (tsubVal_injective (h.trans (map_zero _).symm))
    obtain ⟨l, hl, rfl⟩ := kLow_wt_eq_lowWt hKA (fun a y y' => tensorForm_diagAction_adjoint hU rfl y y') hwK hvS hv0' hμ
    exact cdom_lowWt γ l hl
end ReciprocityTheory.ChartRestriction.DS.TRGap
