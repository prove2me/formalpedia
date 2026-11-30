-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FieldNumbers_FibreNonempty_proof_5257e5f5ea1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:03:00.622747+00:00
-- url     : https://prove2.me/submissions/e1bbbac4-8768-42e3-9a3e-c39dd8f3d88b

import Mathlib
import Definitions.hex_eb.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsFibreNonempty
import Definitions.hex_a9.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDegZeroLocalRing
import Definitions.hex_e1.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDegZeroLocQuot
import Definitions.hex_91.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PFibreNonempty
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_f9.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocQuot_proof_f2e3f8a36e28
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_2d.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_degZeroLoc_algebraMap_contract_coe_ebf358cf7871
import Theorems.hex_46.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_div_mem_degZeroLoc_250927a4bb6d
import Theorems.hex_f8.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiProjPrime_contractPrime_7e3d9fd91401


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.FieldNumbers
namespace FibreNonempty
theorem _root_.solution (h1 : SemilocalFiniteRank.Statement.{u})
    (h2 : DegZeroLocalRing.Statement.{u}) : FibreNonempty.Statement.{u} := by
  intro F _ K K' _ _ _ _ j ι' _ P' hP' n hn hc W hW hWn hle
  have := hP'.isPrime
  by_contra hem
  rw [Set.not_nonempty_iff_eq_empty] at hem
  obtain ⟨hfin, -, -⟩ := h1 F K K' j ι' P' hP' n hn hc W hW hWn hle
  have := hfin
  have hnone : ∀ W' ∈ fibrePrimes j P' W, False := fun W' hW' => by
    rw [hem] at hW'
    exact hW'

  have hB : IsField (degZeroLoc P' (fibrePrimes j P' W)) := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro x hx
    obtain ⟨b, f, g, hf, hg, hgP, -, hxfg⟩ := DegZeroLocQuot.proof F K' ι' P' (fibrePrimes j P' W)
      (fun W' hW' => (hnone W' hW').elim) x.1 x.2
    have hfP : f ∉ P' := by
      intro hfP
      apply hx
      apply Subtype.ext
      rw [hxfg, Ideal.Quotient.eq_zero_iff_mem.mpr hfP, map_zero, zero_div]
      rfl
    refine ⟨⟨_, div_mem_degZeroLoc P' (fibrePrimes j P' W) hg hf hfP
      (fun W' hW' => (hnone W' hW').elim)⟩, ?_⟩
    have hne : ∀ a : MRing ι' F, a ∉ P' →
        algebraMap (MRing ι' F ⧸ P') (FractionRing (MRing ι' F ⧸ P')) (Ideal.Quotient.mk P' a) ≠ 0 :=
      fun a ha => by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
        exact ha
    apply Subtype.ext
    change x.1 * _ = 1
    rw [hxfg, div_mul_div_comm, mul_comm (algebraMap _ _ (Ideal.Quotient.mk P' f))]
    exact div_self (mul_ne_zero (hne g hgP) (hne f hfP))

  have hinj : Function.Injective (algebraMap (degZeroLoc (contractPrime j P') {W})
      (degZeroLoc P' (fibrePrimes j P' W))) := by
    intro x y hxy
    have := congrArg (fun z : degZeroLoc P' (fibrePrimes j P' W) =>
      (z : FractionRing (MRing ι' F ⧸ P'))) hxy
    simp only [degZeroLoc.algebraMap_contract_coe] at this
    exact Subtype.ext ((contractFracMap j P').toRingHom.injective this)
  have : Algebra.IsIntegral (degZeroLoc (contractPrime j P') {W})
      (degZeroLoc P' (fibrePrimes j P' W)) := Algebra.IsIntegral.of_finite _ _
  have hA := isField_of_isIntegral_of_isField hinj hB
  have hdim := (h2 F K (fun k => ι' (j k)) (contractPrime j P')
    (isMultiProjPrime_contractPrime j ι' hP') W hW hle).2 n hc hWn
  rw [ringKrullDim_eq_zero_of_isField hA] at hdim
  exact zero_ne_one hdim
end FibreNonempty
end GroundTheory.Heights₂.Heights.FieldNumbers
