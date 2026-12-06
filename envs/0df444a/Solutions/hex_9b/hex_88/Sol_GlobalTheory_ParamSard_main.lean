-- Prove2me | solution 1 for GlobalTheory.ParamSard.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:20:15.817489+00:00
-- url     : https://prove2.me/submissions/f4b27303-3548-4e5a-b49a-4c4b1b8578f4

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_eb.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_KappaStatementHolds
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_d5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeCoefficientsCommonZerosSimple
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_ParamSard_ae_simple
import Theorems.hex_10.hex_7f.Thm_GlobalTheory_ParamSard_exists_cell
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_9c.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_bchar_ne
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ParamSard
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) , ∀ᵐ t : Fin (nd X + 1) × Fin Xa.N → ℂ, let sf : Fin (nd X + 1) → Frame X.Ψ r → ℂ := fun i x => ∑ j, t (i, j) * Xa.w j x; ∀ x ∈ X.dom, sf 0 x ≠ 0 → (∀ k : Fin (nd X), sf k.succ x = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => sf k.succ (cpt X x z) / sf 0 (cpt X x z) : V (nd X))) 0).det ≠ 0 := by
  intro E _ _ _ r X Xa
  have hsec : ∀ j, X.IsSec Xa.L (Xa.w j) := fun j => (Xa.w_van j).1.1.1
  choose O hO hOb hOc using fun x0 : {x0 // IsOrth X x0} => exists_cell X x0.2
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hae := (ae_ball_iff hT).2 fun (x0 : {x0 // IsOrth X x0}) (_ : x0 ∈ T) =>
    ae_simple (OmF X x0.1) (OntoB.isOpen_OmF X x0.1) (fun j u => Xa.w j (cpt X x0.1 u))
      fun j => OntoB.hol_comp X x0.1 (hsec j).1
  filter_upwards [hae] with t ht sf x hx h0 hk
  have hsf : ∀ i, IsBEq X Xa.L (sf i) := fun i =>
    ⟨DifferentiableOn.fun_sum fun j _ => (hsec j).1.const_mul _, fun y hy b hb => by
      simp only [sf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(hsec j).2.1 y hy b hb]; ring⟩
  have hxU : x ∈ ⋃ i ∈ T, O i := by
    rw [hTU]
    obtain ⟨x1, h1, b, hb, rfl⟩ := ortho_holds r X x hx
    exact Set.mem_iUnion.2 ⟨⟨x1, h1⟩, hOb _ b hb⟩
  obtain ⟨x0, hx0, hxO⟩ := Set.mem_iUnion₂.1 hxU
  obtain ⟨z, hz, b, hb, hxe, hmain⟩ := hOc x0 x hxO
  have hz' : cpt X x0.1 z ∈ X.dom := hz
  have hval : ∀ i, sf i x = bchar Xa.L b * sf i (cpt X x0.1 z) := fun i => by
    rw [← (hsf i).2 _ hz' b hb, ← hxe]
  have h0' : sf 0 (cpt X x0.1 z) ≠ 0 := right_ne_zero_of_mul (hval 0 ▸ h0)
  have hk' : ∀ k : Fin (nd X), sf k.succ (cpt X x0.1 z) = 0 := fun k =>
    (mul_eq_zero.1 (hval k.succ ▸ hk k)).resolve_left (OntoE.bchar_ne X _ hb)
  exact hmain Xa.L (sf 0) (fun k => sf k.succ) (hsf 0) (fun k => hsf k.succ) h0'
    (ht x0 hx0 z hz h0' hk')
