-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.oneClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:20.270429+00:00
-- url     : https://prove2.me/submissions/5b2d9cd2-9914-4fab-acf4-512859076e06

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeStdLatAndAct
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRepsOfFg
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabiliserFiniteCosetsMod
import Definitions.hex_4d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotent
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralPeriodicEqMeasureMulSumCosets
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolFreePerLatStdLat
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexPerLat
import Definitions.hex_f3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecAuxiliaryBasisVectorSumFinApply
import Theorems.hex_21.hex_57.Thm_GlobalTheory_RootEx_UnfoldShape_relIndex_mul_mulVol
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_RootEx_UnfoldShape_coe_ne_zero
import Theorems.hex_a2.hex_fb.Thm_GlobalTheory_RootEx_UnfoldShape_mem_int_of_psi
import Theorems.hex_61.hex_c9.Thm_GlobalTheory_RootEx_UnfoldShape_smul_mem_Yle
import Theorems.hex_f7.hex_ee.Thm_GlobalTheory_RootEx_UnfoldShape_colMat_eq_zero
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_RootEx_UnfoldShape_mulVec_auxiliaryBasisVectorSumFin_apply
import Theorems.hex_f5.hex_73.Thm_GlobalTheory_RootEx_UnfoldShape_act_embX
import Theorems.hex_bb.hex_af.Thm_GlobalTheory_RootEx_ChainLattice_isLattice_chainLat_and_comap
import Theorems.hex_49.hex_5f.Thm_GlobalTheory_RootEx_UnfoldFlag_exists_unipotent
import Theorems.hex_ca.hex_f1.Thm_GlobalTheory_RootEx_UnfoldShape_act_mul
import Theorems.hex_1c.hex_89.Thm_GlobalTheory_RootEx_UnfoldShape_act_one
import Theorems.hex_61.hex_d1.Thm_GlobalTheory_RootEx_UnfoldShape_colMat_smul
import Theorems.hex_d7.hex_3b.Thm_GlobalTheory_RootEx_UnfoldShape_exists_eq_act_stdLat
import Theorems.hex_e5.hex_da.Thm_GlobalTheory_RootEx_UnfoldShape_exists_pt_ne_zero
import Theorems.hex_e8.hex_e7.Thm_GlobalTheory_RootEx_UnfoldShape_mapsInto_colMat
import Theorems.hex_9d.hex_df.Thm_GlobalTheory_RootEx_UnfoldShape_opE_translate
import Theorems.hex_86.hex_38.Thm_GlobalTheory_RootEx_UnfoldShape_pt_eq
import Theorems.hex_d6.hex_22.Thm_GlobalTheory_RootEx_UnfoldShape_scaled_basis_mem_chainLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
set_option linter.unusedSectionVars false
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.RootEx.UnfoldShape
theorem _root_.solution (hc : 1 ≤ c) {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) {ψ : AddChar k Circle} (hψ : HasConductor ψ 1)
    {ν : Measure k} (hν : IsUnitVol ν) (L' : Submodule 𝒪[k] (n' → k)) : OneClass ϖ ψ ν n hc L' := by
  intro Λ hΛ Ψ _ hS hP hE
  have := hν.1
  have h0 := coe_ne_zero hϖ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, opE ψ ν 1 Ψ x₀ ≠ 0 := Function.ne_iff.1 hE
  obtain ⟨y, hy, hΨ⟩ := exists_pt_ne_zero hx₀
  have hmap := hS _ hΨ
  have h1 : ∀ i : Fin c, (Λ ⊓ Yle k n c (i.val + 1)).map (LinearMap.proj (Sum.inr i)) =
      Submodule.span 𝒪[k] {(ϖ : k) ^ (i.val + 1)} := by
    intro i
    apply le_antisymm
    · have key : ∀ v ∈ Λ ⊓ Yle k n c (i.val + 1), ψ (-(v (Sum.inr i) / (ϖ : k) ^ (i.val + 1))) = 1 := by
        intro v hv
        let z : Fin c → (n ⊕ Fin c → k) := Pi.single i (((ϖ : k) ^ (i.val + 2))⁻¹ • v)
        have hz : ∀ j, (ϖ : k) ^ (j.val + 2) • z j ∈ Λ := by
          intro j
          rcases eq_or_ne j i with rfl | hj
          · simp only [z, Pi.single_eq_same]
            rw [smul_inv_smul₀ (pow_ne_zero _ h0)]
            exact hv.1
          · simp [z, hj]
        have hz' : ∀ j, ((ϖ : k) • z) j ∈ Yle k n c (j.val + 1) := by
          intro j
          rcases eq_or_ne j i with rfl | hj
          · simp only [z, Pi.smul_apply, Pi.single_eq_same]
            exact smul_mem_Yle _ (smul_mem_Yle _ hv.2)
          · simp [z, hj]
        have := opE_translate ψ ν hz' (fun x => by
          rw [colMat_smul]; exact hP x _ (mapsInto_colMat hz)) x₀
        have h2 : (ψ (-∑ j, ((ϖ : k) • z) j (Sum.inr j)) : ℂ) = 1 :=
          mul_right_cancel₀ hx₀ (by rw [one_mul]; exact this.symm)
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [z, hj]) (by simp)] at h2
        rw [← Circle.coe_eq_one, ← h2]
        congr 3
        simp only [z, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        field_simp
        ring
      rintro _ ⟨v, hv, rfl⟩
      have := mem_int_of_psi hψ (s := v (Sum.inr i) / (ϖ : k) ^ (i.val + 1)) fun a => by
        have := key _ (Submodule.smul_mem _ a hv)
        rw [← this]
        congr 2
        simp [Subring.smul_def, mul_div_assoc]
      refine Submodule.mem_span_singleton.2 ⟨⟨_, this⟩, ?_⟩
      simp [Subring.smul_def, h0]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨_, ⟨hmap _ (scaled_basis_mem_chainLattice ϖ L' i.castSucc), fun l hl => ?_⟩, ?_⟩
      · rw [Matrix.mulVec_smul, Pi.smul_apply, mulVec_auxiliaryBasisVectorSumFin_apply, pt_eq, Matrix.add_apply,
          colMat_eq_zero hy _ _ (by simp; omega)]
        have : l.val ≠ i.val := by omega
        simp [basePt, this]
      · rw [LinearMap.proj_apply, Matrix.mulVec_smul, Pi.smul_apply, mulVec_auxiliaryBasisVectorSumFin_apply, pt_eq, Matrix.add_apply,
          colMat_eq_zero hy _ _ (by simp)]
        simp [basePt]
  have h2 : (ϖ : k) • aux k n (⟨0, hc⟩ : Fin c) ∈ Λ := by
    have := hmap _ (scaled_basis_mem_chainLattice ϖ L' 0)
    convert this using 1
    ext r
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, mulVec_auxiliaryBasisVectorSumFin_apply]
    rcases r with r | r
    · simp [pt_eq, basePt, colMat, aux]
    · simp only [pt_eq, basePt, colMat, aux, Pi.single_apply, Fin.ext_iff]
      by_cases hr : r.val = 0 <;> simp [hr, Fin.ext_iff]
  obtain ⟨u, hu, huΛ⟩ := GlobalTheory.RootEx.UnfoldFlag.exists_unipotent k n c hc ϖ h0 Λ h1 h2
  refine ⟨h1, h2, ⟨u, hu, huΛ⟩, ?_⟩
  obtain ⟨g, hg⟩ := GlobalTheory.RootEx.UnfoldShape.exists_eq_act_stdLat k n _ ((GlobalTheory.RootEx.ChainLattice.isLattice_chainLat_and_comap k n c).2 Λ hΛ)
  refine ⟨u⁻¹ * embX c g, mul_mem (inv_mem (Subgroup.mem_sup_right hu)) (Subgroup.mem_sup_left ⟨g, rfl⟩), ?_⟩
  rw [act_mul, act_embX, ← hg, ← huΛ, ← act_mul, inv_mul_cancel, act_one]
end GlobalTheory.RootEx.UnfoldShape
