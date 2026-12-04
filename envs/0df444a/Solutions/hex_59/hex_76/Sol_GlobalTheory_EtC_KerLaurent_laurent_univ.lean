-- Prove2me | solution 1 for GlobalTheory.EtC.KerLaurent.laurent_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:19:18.713999+00:00
-- url     : https://prove2.me/submissions/27374885-e774-49d4-aebd-f06973d9782d

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjectiveStatement
import Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
import Theorems.hex_3d.hex_97.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_C
import Theorems.hex_0d.hex_03.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_T
import Theorems.hex_2f.hex_9e.Thm_GlobalTheory_EtC_GmStep_laurentMap_T
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KerLaurent
variable (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
namespace GlobalTheory.EtC.KerLaurent
theorem _root_.solution (R : Type) [CommRing R] (g : Fin (1 + 1) → (LaurentPolynomial A' →+* R))
    (hg : ∀ j, (g j).comp (laurentMap (algebraMap A A')) = (g 0).comp (laurentMap (algebraMap A A'))) :
    ∃! φ : LaurentPolynomial (A' ⊗[A] A') →+* R, ∀ j, φ.comp (laurentMap (inc A A' j)) = g j := by
  have hLC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (a : S),
      laurentMap f (LaurentPolynomial.C a) = LaurentPolynomial.C (f a) :=
    fun f a => RingHom.congr_fun (GmPhiNat.laurentMap_C f) a
  have hgC : ∀ (j : Fin (1 + 1)) (a : A), g j (LaurentPolynomial.C (algebraMap A A' a)) =
      g 0 (LaurentPolynomial.C (algebraMap A A' a)) := by
    intro j a
    have := RingHom.congr_fun (hg j) (LaurentPolynomial.C a)
    simp only [RingHom.comp_apply, hLC] at this
    exact this
  have hgT : ∀ j : Fin (1 + 1), g j (LaurentPolynomial.T 1) = g 0 (LaurentPolynomial.T 1) := by
    intro j
    have := RingHom.congr_fun (hg j) (LaurentPolynomial.T 1)
    simp only [RingHom.comp_apply, GmPhiNat.laurentMap_T] at this
    exact this
  letI : Algebra A R := ((g 0).comp ((LaurentPolynomial.C : A' →+* LaurentPolynomial A').comp (algebraMap A A'))).toAlgebra
  let g0 : A' →ₐ[A] R := ⟨(g 0).comp LaurentPolynomial.C, fun r => rfl⟩
  let g1 : A' →ₐ[A] R := ⟨(g 1).comp LaurentPolynomial.C, fun r => by
    change g 1 (LaurentPolynomial.C (algebraMap A A' r)) = g 0 (LaurentPolynomial.C (algebraMap A A' r))
    exact hgC 1 r⟩
  let ψ0 : A' ⊗[A] A' →ₐ[A] R := Algebra.TensorProduct.lift g0 g1 (fun _ _ => Commute.all _ _)
  let u : Rˣ := Units.map (g 0 : LaurentPolynomial A' →* R) (laurentVarUnit A')
  have hu : (u : R) = g 0 (LaurentPolynomial.T 1) := rfl
  let ψ : LaurentPolynomial (A' ⊗[A] A') →+* R := LaurentPolynomial.eval₂ ψ0.toRingHom u
  have hψC : ∀ x, ψ (LaurentPolynomial.C x) = ψ0 x := fun x => LaurentPolynomial.eval₂_C _ _ _
  have hψT : ψ (LaurentPolynomial.T 1) = g 0 (LaurentPolynomial.T 1) := by
    simp [ψ, LaurentPolynomial.eval₂_T, hu]
  refine ⟨ψ, fun j => ?_, fun φ hφ => ?_⟩
  · refine laurent_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, hLC, hψC]
      fin_cases j
      · change ψ0 (a ⊗ₜ 1) = g 0 (LaurentPolynomial.C a)
        simp [ψ0, g0]
      · change ψ0 (1 ⊗ₜ a) = g 1 (LaurentPolynomial.C a)
        simp [ψ0, g1]
    · simp only [RingHom.comp_apply, GmPhiNat.laurentMap_T, hψT, hgT j]
  · have hC : ∀ x, φ (LaurentPolynomial.C x) = ψ (LaurentPolynomial.C x) := by
      intro x
      rw [hψC]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have e : a ⊗ₜ[A] b = (a ⊗ₜ[A] (1 : A')) * ((1 : A') ⊗ₜ[A] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h0 := RingHom.congr_fun (hφ 0) (LaurentPolynomial.C a)
        have h1 := RingHom.congr_fun (hφ 1) (LaurentPolynomial.C b)
        simp only [RingHom.comp_apply, hLC] at h0 h1
        rw [e, map_mul, map_mul, map_mul]
        change φ (LaurentPolynomial.C (a ⊗ₜ[A] 1)) * φ (LaurentPolynomial.C (1 ⊗ₜ[A] b)) = _
        rw [show (a ⊗ₜ[A] (1 : A')) = inc A A' 0 a from rfl, show ((1 : A') ⊗ₜ[A] b) = inc A A' 1 b from rfl, h0, h1]
        simp [ψ0, g0, g1]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    refine laurent_ext hC ?_
    have h0 := RingHom.congr_fun (hφ 0) (LaurentPolynomial.T 1)
    simp only [RingHom.comp_apply, GmPhiNat.laurentMap_T] at h0
    rw [h0, hψT]
end GlobalTheory.EtC.KerLaurent
