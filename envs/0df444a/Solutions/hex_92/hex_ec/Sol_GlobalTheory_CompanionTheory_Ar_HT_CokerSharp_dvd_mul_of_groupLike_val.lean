-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.CokerSharp.dvd_mul_of_groupLike_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:50:51.787463+00:00
-- url     : https://prove2.me/submissions/511344f5-89d1-4db6-be05-c29c38e5e8e0

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Theorems.hex_b0.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_HT_CokerSharp_dvd_mul_of_groupLike
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_15.hex_f7.Thm_GlobalTheory_GroupLikeDerivation_dvd_mul_of_groupLike
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_GroupLikeDerivation_exists_isGroupLikeElem
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_GroupLikeDerivation_inlHom_mul_inrHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDiv
open GlobalTheory.GroupLikeDerivation (extProd extProd_tmul inlHom inrHom mulHom extendHom inlHom_mul_inrHom
  exists_isGroupLikeElem)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
variable {C : Type} [Field C] (v : Valuation C NNReal)
namespace GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
theorem _root_.solution (p : ℕ) [Fact p.Prime] [hac : IsAlgClosed C] [h0 : CharZero C]
    (O : Type) [CommRing O] [hA : Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1)
    (B : Type) [CommRing B] [Bialgebra O B] [Coalgebra.IsCocomm O B]
    [Module.Finite O B] [Module.Projective O B] (q : O) (hq : q ≠ 0)
    (D : B →ₗ[O] O)
    (hD : ∀ a b : B, q ∣ D (a * b) - Coalgebra.counit (R := O) a * D b -
      Coalgebra.counit (R := O) b * D a)
    (hu : ∀ u : B, IsGroupLikeElem O u → q ∣ D u)
    (κ : O) (hκ : v (algebraMap O C κ) ^ (p - 1) ≤ v (p : C)) (a : B) :
    q ∣ κ * D a := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hpc : (p : C) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have hv0 : 0 < ((v (p : C) : NNReal) : ℝ) := by
    have : v (p : C) ≠ 0 := (Valuation.ne_zero_iff v).2 hpc
    exact_mod_cast pos_iff_ne_zero.2 this
  have hv1 : ((v (p : C) : NNReal) : ℝ) < 1 := by exact_mod_cast hp
  have hL : Real.log (v (p : C) : NNReal) < 0 := Real.log_neg hv0 hv1
  obtain ⟨s, hs, hps⟩ : ∃ s : ℝ, 0 < s ∧ ((v (p : C) : NNReal) : ℝ) ^ s = (p : ℝ)⁻¹ := by
    refine ⟨Real.log p / (-Real.log (v (p : C) : NNReal)),
      div_pos (Real.log_pos hp1) (neg_pos.2 hL), ?_⟩
    rw [Real.rpow_def_of_pos hv0, show Real.log (v (p : C) : NNReal) *
      (Real.log p / (-Real.log (v (p : C) : NNReal))) = -Real.log p by
        field_simp [hL.ne], Real.exp_neg, Real.exp_log (by linarith)]
  letI nf : NormedField C := (absOf v s hs).toNormedField
  have hnorm : ∀ x : C, ‖x‖ = ((v x : NNReal) : ℝ) ^ s := fun x => rfl
  have hpn : ‖(p : C)‖ = (p : ℝ)⁻¹ := by rw [hnorm, hps]
  letI nnf : NontriviallyNormedField C := NontriviallyNormedField.ofNormNeOne
    ⟨(p : C), hpc, by rw [hpn]; exact (inv_lt_one_of_one_lt₀ hp1).ne⟩
  have ult : IsUltrametricDist C :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      fun x y => rpow_add_le v s hs x y
  have hinj : Function.Injective (algebraMap O C) := hv.hom_inj
  have h1 : ∀ o : O, ‖algebraMap O C o‖ ≤ 1 := fun o => by
    rw [hnorm]
    exact Real.rpow_le_one (NNReal.coe_nonneg _) (by exact_mod_cast hv.map_le_one o) hs.le
  have h2 : ∀ z : C, ‖z‖ ≤ 1 → z ∈ (algebraMap O C).range := fun z hz => by
    refine hv.exists_of_le_one ?_
    by_contra hlt
    have h3 : (1 : ℝ) < ((v z : NNReal) : ℝ) := by exact_mod_cast not_le.1 hlt
    rw [hnorm] at hz
    exact absurd (Real.one_lt_rpow h3 hs) (not_lt.2 hz)
  have hcl : ∀ z : C, IsIntegral O z → z ∈ (algebraMap O C).range := fun z hz =>
    hv.exists_of_le_one (hv.mem_of_integral hz)
  have hc : ‖algebraMap O C κ‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    have hk : ‖algebraMap O C κ‖ ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
      rw [← hps, hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _), mul_comm,
        Real.rpow_mul (NNReal.coe_nonneg _), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hκ) hs.le
    have hx : ‖algebraMap O C κ‖ ^ ((p : ℝ) - 1) ≤ (p : ℝ)⁻¹ := by
      rw [show (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hpp.one_le, Nat.cast_one],
        Real.rpow_natCast]
      exact hk
    rw [one_div, Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
    exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) (by linarith)).2 hx
  exact @dvd_mul_of_groupLike C nnf ult hac h0 p _ hpn O _ hA hinj h1 h2 hcl B _ _ _ _ _ q hq D hD
    hu κ hc a
end GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
