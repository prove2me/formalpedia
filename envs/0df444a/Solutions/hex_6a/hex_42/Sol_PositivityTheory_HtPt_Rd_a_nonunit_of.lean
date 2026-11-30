-- Prove2me | solution 1 for PositivityTheory.HtPt.Rd.a_nonunit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:30.920593+00:00
-- url     : https://prove2.me/submissions/1f927a0e-fe75-4045-94d3-70c4ea47ade8

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c1.hex_dc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PowCongr
import Definitions.hex_aa.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdBase
import Definitions.hex_49.hex_94.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacterStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigenStatement
import Definitions.hex_1e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProductStatement
import Definitions.hex_8e.hex_57.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdNonunit
import Theorems.hex_42.hex_c1.Thm_PositivityTheory_HtPt_Rd_sq_le_aug
import Theorems.hex_a8.hex_53.Thm_PositivityTheory_HtPt_Rd_adjoin_decomp
import Theorems.hex_71.hex_e1.Thm_PositivityTheory_HtPt_Rd_proj_add
import Theorems.hex_2c.hex_79.Thm_PositivityTheory_HtPt_Rd_proj_line
import Theorems.hex_59.hex_f0.Thm_PositivityTheory_HtPt_Rd_proj_self
import Theorems.hex_17.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_mem_aug
import Theorems.hex_b2.hex_f9.Thm_GlobalTheory_CompanionTheory_Relay_fundamental_ideal_frobenius_product
import Theorems.hex_da.hex_0f.Thm_GlobalTheory_T_character_ideal_principal_eigen
import Theorems.hex_3b.hex_68.Thm_GlobalTheory_T_fundamental_ideal_frobenius_product
import Theorems.hex_da.hex_ea.Thm_GlobalTheory_T_stable_hopf_order_fundamental_character
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_T_stable_hopf_order_subgroup_translation
import Theorems.hex_f2.hex_5f.Thm_PositivityTheory_HtPt_Rc_sq_pull
import Theorems.hex_af.hex_cc.Thm_PositivityTheory_HtPt_Rd_eig_zero
import Theorems.hex_1c.hex_b5.Thm_PositivityTheory_HtPt_Rd_mem_aug
import Theorems.hex_36.hex_dd.Thm_PositivityTheory_HtPt_Rd_sq_pull
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_0b.hex_ed.Thm_ReciprocityTheory_PGsh_Up_mem_aug


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
namespace PositivityTheory.HtPt.Rd
theorem _root_.solution (hproj : type_of% @GlobalTheory.T.stable_hopf_order_fundamental_character) (hstep : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_translation)
    (hom : type_of% @GlobalTheory.T.fundamental_ideal_frobenius_product) : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (K : Submodule F N) (t : N), t ∉ K → GenAF p AA.carrier K.toAddSubgroup → ∀ τ : MulChar F R, IsFund p τ → ∀ c' c : R, idealX AA.carrier K t τ = Ideal.span {c'} → idealX AA.carrier K t (τ ^ p) = Ideal.span {c} → v (algebraMap R C c') ^ p < v (algebraMap R C c) → c ∈ idealD p AA.carrier K t (τ ^ p) := by
  intro p hp C _ _ _ v R _ _ hv hp1 F _ _ _ _ f hF N _ _ _ _ AA hst K t ht hgen τ hτ c' c hc' hc hlt
  obtain ⟨⟨S, hS, hSst⟩, -⟩ := hstep p C v R hv hp1 F f hF N AA hst K t ht
  have hprin := GlobalTheory.T.character_ideal_principal_eigen p C v R hv hp1 F f hF S hSst
  choose cc hcc0 hcc using fun χ => (hprin χ).1
  have hcm : c ∈ idealX AA.carrier K t (τ ^ p) := by rw [hc]; exact Ideal.mem_span_singleton_self c
  obtain ⟨g₀, hg₀, e₀⟩ := hcm
  have e1 : ∀ a : F, g₀ (a • t) = algebraMap R C (c * (τ ^ p) a) := fun a => by
    have := congrFun e₀ a
    simpa [LinearMap.funLeft_apply, Algebra.smul_def] using this
  have hmul : ∀ a ∈ invFun AA.carrier K.toAddSubgroup, ∀ b ∈ invFun AA.carrier K.toAddSubgroup,
      a * b ∈ invFun AA.carrier K.toAddSubgroup := fun a ha b hb =>
    ⟨AA.mul_mem a b ha.1 hb.1, fun x k hk => by
      rw [Pi.mul_apply, Pi.mul_apply, ha.2 x k hk, hb.2 x k hk]⟩
  obtain ⟨r, h, ⟨hh, hh0⟩, w, hw, e⟩ := adjoin_decomp p (M := invFun AA.carrier K.toAddSubgroup)
    ⟨AA.one_mem, fun _ _ _ => rfl⟩ hmul (fun a ha => AA.le_int ha.1) (hgen hg₀)
  have hw0 := (mem_aug.1 (sq_le_aug hmul hw)).2
  have hr : r • (1 : N → C) = 0 := by
    have h1 := congrFun e 0
    have h2 := e1 0
    rw [zero_smul, MulChar.map_zero, mul_zero, map_zero] at h2
    rw [h2, Pi.add_apply, Pi.add_apply, (mem_aug.1 hh0).2, hw0, add_zero, add_zero] at h1
    funext x
    exact h1.symm
  rw [hr, zero_add] at e
  have hwS : w ∘ LinearMap.toSpanSingleton F N t ∈ sqIdeal (augIdeal S.carrier) :=
    sq_pull _ (fun g hg => by rw [hS]; exact ⟨g, hg, rfl⟩) hw
  have hwS' := sq_le_aug (fun a ha b hb => S.mul_mem a b ha hb) hwS
  obtain ⟨w1, -, -, -, w5⟩ := hproj p C v R hv hp1 F f hF F S hSst τ hτ _ hwS'
  obtain ⟨ρ, -, hρ⟩ := ((hprin (τ ^ p)).2 _).1 (w1 (τ ^ p))
  have hρ1 := w5 hwS (τ ^ p)
  have hρ2 : ρ ∈ Ideal.span {cc (τ ^ p ^ 0) ^ p} := by
    refine ((hom p C v R hv hp1 F f hF S hSst τ hτ (fun n => cc (τ ^ p ^ n)) (fun n => hcc _)
      0).1 ρ).1 ?_
    rw [zero_add, pow_one, ← hρ]
    exact hρ1
  have hcc' : cc (τ ^ p ^ 0) ∈ Ideal.span {c'} := by
    rw [← hc', idealX, ← hS, pow_zero, pow_one, hcc]
    exact Ideal.mem_span_singleton_self _
  have hρ3 : v (algebraMap R C ρ) < v (algebraMap R C c) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [← map_pow, ← map_pow]
    exact hv.le_of_dvd ((pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 hcc') p).trans
      (Ideal.mem_span_singleton.1 hρ2))
  have hwt : proj (τ ^ p) w t = algebraMap R C ρ := by
    rw [← proj_line, hρ]
    simp
  have hht : proj (τ ^ p) h t = algebraMap R C (c - ρ) := by
    have := proj_self (τ ^ p) g₀ t c e1
    rw [e, proj_add, hwt] at this
    rw [map_sub, ← this, add_sub_cancel_right]
  obtain ⟨q1, -, q3, q4, -⟩ := hproj p C v R hv hp1 F f hF N AA hst τ hτ h
    (mem_aug.2 ⟨hh.1.1, (mem_aug.1 hh0).2⟩)
  have hD : c - ρ ∈ idealD p AA.carrier K t (τ ^ p) := by
    refine ⟨proj (τ ^ p) h, q3 ⟨hh.1.1, hh.2⟩ _, fun a x => ?_, fun k hk => ?_, ?_⟩
    · rw [(q1 (τ ^ p)).2 a x, sub_self]; exact Submodule.zero_mem _
    · have := (q4 K hh.1 (τ ^ p)).2 0 k hk
      rw [zero_add, eig_zero (q1 (τ ^ p))] at this
      rw [this]; exact Submodule.zero_mem _
    · rw [hht, sub_self]; exact Submodule.zero_mem _
  have hdvd : c - ρ ∣ c := by
    apply hv.dvd_of_le
    rw [map_sub, v.map_sub_eq_of_lt_left hρ3]
  exact Ideal.mem_of_dvd _ hdvd hD
end PositivityTheory.HtPt.Rd
