-- Prove2me | solution 1 for UpperTheory.V.U3.Mop.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:47.604763+00:00
-- url     : https://prove2.me/submissions/8f85be2d-746b-4d6e-8cb6-c0b06d0a3510

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8b.hex_cf.Thm_GlobalTheory_algHom_sub_aeval_truncTotal_mem
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.U3 UpperTheory.V.U3.Mop
namespace UpperTheory.V.U3.Mop
theorem _root_.solution {O X R σ : Type} [CommRing O] [AddCommGroup X] [CommRing R] [Algebra O R] [Finite σ] (wt : σ → X)
    (Φ : MvPowerSeries σ O →ₐ[O] R) (m : Ideal R) (𝓑 : X → Submodule O R) (h1 : (1 : R) ∈ 𝓑 0)
    (hmul : ∀ i j, ∀ a ∈ 𝓑 i, ∀ b ∈ 𝓑 j, a * b ∈ 𝓑 (i + j))
    (hm : ∀ s, Φ (MvPowerSeries.X s) ∈ m) (hB : ∀ s, Φ (MvPowerSeries.X s) ∈ 𝓑 (wt s)) (j : X)
    (F : MvPowerSeries σ O) (hF : F ∈ wtPart O wt j) (n : ℕ) : ∃ y ∈ 𝓑 j, Φ F - y ∈ m ^ n := by
  classical
  refine ⟨_, ?_, GlobalTheory.algHom_sub_aeval_truncTotal_mem Φ hm n F⟩
  have hpow : ∀ s (k : ℕ), Φ (MvPowerSeries.X s) ^ k ∈ 𝓑 (k • wt s) := fun s k => by
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, succ_nsmul]; exact hmul _ _ _ ih _ (hB s)
  have hmon : ∀ d : σ →₀ ℕ, (d.prod fun s k => Φ (MvPowerSeries.X s) ^ k) ∈ 𝓑 (Finsupp.weight wt d) := fun d => by
    induction d using Finsupp.induction_linear with
    | zero => simpa using h1
    | add f g hf hg =>
      rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), map_add]
      exact hmul _ _ _ hf _ hg
    | single i k =>
      rw [Finsupp.prod_single_index (by simp), Finsupp.weight_single]
      exact hpow i k
  rw [(MvPowerSeries.truncTotal n F).as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have hw : Finsupp.weight wt d = j := by
    by_contra hne
    refine MvPolynomial.mem_support_iff.1 hd ?_
    by_cases hlt : Finsupp.degree d < n
    · rw [MvPowerSeries.coeff_truncTotal _ hlt]; exact hF d hne
    · exact MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.1 hlt)
  exact hw ▸ hmon d
end UpperTheory.V.U3.Mop
