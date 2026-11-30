-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.torsion_integral_and_distinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:13:10.055573+00:00
-- url     : https://prove2.me/submissions/b02412da-217a-4891-bd09-52fea43c83d0

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_2b.hex_8d.Thm_GlobalTheory_MomOne_TorsionReduction_norm_x_le_one
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_MomOne_TorsionReduction_norm_x_sub_eq_one
import Theorems.hex_95.hex_df.Thm_GlobalTheory_MomOne_Mdl_exists_pointHom
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
open Classical
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution (q : ℕ) [Fact q.Prime] (M : Mdl q) (N : ℕ) (hM : M.Ok)
    (hN : Nat.Coprime N q) :
    (∀ p : ℂ, (N : ℂ) * p ∈ M.L.lattice → p ∉ M.L.lattice → ‖M.ι (M.x p)‖ ≤ 1) ∧
    ∀ p p' : ℂ, (N : ℂ) * p ∈ M.L.lattice → (N : ℂ) * p' ∈ M.L.lattice → p ∉ M.L.lattice →
      p' ∉ M.L.lattice → p + p' ∉ M.L.lattice → p - p' ∉ M.L.lattice →
      ‖M.ι (M.x p) - M.ι (M.x p')‖ = 1 := by
  obtain ⟨φ, -, hker, hφ⟩ := Mdl.exists_pointHom q M hM
  obtain ⟨-, h₁, h₂, h₃, h₄, h₆, hΔ, -, -⟩ := hM
  have hNn : ‖(N : ℂ_[q])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 hN.symm
  have int : ∀ (p : ℂ) (x y : ℂ_[q]) (h), (N : ℂ) * p ∈ M.L.lattice →
      φ p = Affine.Point.some x y h → ‖x‖ ≤ 1 := fun p x y h hp e => by
    refine norm_x_le_one (W := M.W.toAffine) h₁ h₂ h₃ h₄ h₆ N x y h hNn ?_
    rw [← e, ← map_nsmul, hker, nsmul_eq_mul]
    exact hp
  refine ⟨fun p hp hp' => ?_, fun p p' hp hp' np np' ns nd => ?_⟩
  · obtain ⟨h, e⟩ := hφ p hp'
    exact int p _ _ h hp e
  obtain ⟨h, e⟩ := hφ p np
  obtain ⟨h', e'⟩ := hφ p' np'
  have hx : M.ι (M.x p) ≠ M.ι (M.x p') := fun hx => by
    rcases Affine.Y_eq_of_X_eq h.1 h'.1 hx with hy | hy
    · refine nd ((hker _).1 ?_)
      rw [map_sub, e, e', sub_eq_zero]
      simp only [Affine.Point.some.injEq]
      exact ⟨hx, hy⟩
    · refine ns ((hker _).1 ?_)
      rw [map_add, e, e', Affine.Point.add_of_Y_eq hx hy]
  refine norm_x_sub_eq_one (W := M.W.toAffine) h₁ h₂ h₃ h₄ h₆ hΔ h.1 h'.1 hx (int p _ _ h hp e)
    (int p' _ _ h' hp' e') ?_ ?_
  · rw [← Affine.slope_of_X_ne (W := M.W.toAffine) hx]
    exact int (p + p') _ _ _ (by rw [mul_add]; exact add_mem hp hp')
      (by rw [map_add, e, e', Affine.Point.add_of_X_ne hx])
  · rw [← Affine.slope_of_X_ne (W := M.W.toAffine) hx]
    exact int (p - p') _ _ _ (by rw [mul_sub]; exact sub_mem hp hp')
      (by rw [map_sub, e, e', sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx])
end GlobalTheory.MomOne.TorsionReduction
