-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.sum_inPar_psiG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:26.415931+00:00
-- url     : https://prove2.me/submissions/9de4a8fc-4d80-4259-a7a9-c18b7dd64d7a

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_cb.hex_b5.Thm_GlobalTheory_Shin_PrimOrth_mem_headSub
import Theorems.hex_ae.hex_e4.Thm_GlobalTheory_Shin_PrimOrth_single_mem_headSub
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Shin_PrimOrth_mapsTo_headSub
import Theorems.hex_77.hex_18.Thm_GlobalTheory_Shin_PrimOrth_unitPar_add_iff
import Theorems.hex_c9.hex_8d.Thm_GlobalTheory_Shin_PrimOrth_tl_add
import Theorems.hex_17.hex_71.Thm_GlobalTheory_CuspGL_isPrimitive_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PrimOrth
namespace GlobalTheory.Shin.PrimOrth
theorem _root_.solution {F : Type} [Field F] [Finite F] (R : F[X] → ℂ) (hR : IsAdditive R) (a n : ℕ)
    (ha : 0 < a) (han : a < n) (α : GL (Fin a) F → ℂ) :
    ∑ᶠ p : GL (Fin n) F, (if InPar a p then α (tlG a p) else 0) * star (psiG R n p) = 0 := by
  classical
  haveI := Fintype.ofFinite F
  let ψ : Matrix (Fin n) (Fin n) F → ℂ := fun M => psi R (Fin n → F) (Matrix.toLin' M)
  let β : Matrix (Fin n) (Fin n) F → ℂ := fun M => α (toG (tl a M))
  let G : Matrix (Fin n) (Fin n) F → ℂ := fun M =>
    if IsUnit M ∧ InParM a M then β M * star (ψ M) else 0
  have stepA : ∑ᶠ p : GL (Fin n) F, (if InPar a p then α (tlG a p) else 0) * star (psiG R n p) =
      ∑ M, G M := by
    rw [finsum_eq_sum_of_fintype]
    have himg : (Finset.univ : Finset (GL (Fin n) F)).image (fun p : GL (Fin n) F => p.val) =
        Finset.univ.filter IsUnit := by
      ext M; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]; exact Iff.rfl
    have := Finset.sum_image (s := (Finset.univ : Finset (GL (Fin n) F)))
      (g := fun p : GL (Fin n) F => p.val)
      (f := fun M => (if InParM a M then β M else 0) * star (ψ M)) (fun x _ y _ h => Units.ext h)
    rw [himg, Finset.sum_filter] at this
    rw [show ∑ M, G M = ∑ M, if IsUnit M then (if InParM a M then β M else 0) * star (ψ M) else 0 from
      Finset.sum_congr rfl fun M _ => by simp only [G]; split_ifs <;> simp_all]
    rw [this]; rfl
  have hA0 : headSub (F := F) a n ≠ ⊥ := by
    intro h
    have hmem := single_mem_headSub (F := F) (⟨0, by omega⟩ : Fin n) ha
    rw [h, Submodule.mem_bot] at hmem
    have := congrFun hmem ⟨0, by omega⟩
    simp at this
  have hAtop : headSub (F := F) a n ≠ ⊤ := by
    intro h
    have hmem : (Pi.single (⟨a, han⟩ : Fin n) (1 : F) : Fin n → F) ∈ headSub a n := by rw [h]; trivial
    have := (mem_headSub _).1 hmem ⟨a, han⟩ le_rfl
    simp at this
  let Nfin : Finset (Matrix (Fin n) (Fin n) F) :=
    Finset.univ.filter (fun H => Matrix.toLin' H ∈ nilRad (headSub (F := F) a n))
  have hNcoe : (↑Nfin : Set (Matrix (Fin n) (Fin n) F)) = Matrix.toLin' ⁻¹' nilRad (headSub (F := F) a n) := by
    ext; simp [Nfin]
  have fiber : ∀ M, ∑ h ∈ Nfin, G (M + h) = 0 := by
    intro M
    by_cases hM : IsUnit M ∧ InParM a M
    · have e1 : ∀ h ∈ Nfin, G (M + h) = β M * star (ψ (M + h)) := by
        intro h hh
        have hh' : Matrix.toLin' h ∈ nilRad (headSub (F := F) a n) := (Finset.mem_filter.1 hh).2
        have hu : IsUnit (M + h) ∧ InParM a (M + h) := (unitPar_add_iff M h hh').2 hM
        simp only [G, if_pos hu, β, tl_add M h hh']
      have hprim := GlobalTheory.CuspGL.isPrimitive_psi F (Fin n → F) R hR (headSub a n) hA0 hAtop
        (Matrix.toLin' M) (mapsTo_headSub M hM.2)
      rw [← Set.image_preimage_eq (nilRad (headSub (F := F) a n)) Matrix.toLin'.surjective,
        finsum_mem_image (Matrix.toLin'.injective.injOn), ← hNcoe, finsum_mem_coe_finset] at hprim
      have e2 : ∑ h ∈ Nfin, β M * star (ψ (M + h)) = β M * star (∑ h ∈ Nfin, ψ (M + h)) := by
        rw [star_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl e1, e2]
      simp only [ψ, map_add]
      rw [hprim, star_zero, mul_zero]
    · refine Finset.sum_eq_zero fun h hh => ?_
      have hh' : Matrix.toLin' h ∈ nilRad (headSub (F := F) a n) := (Finset.mem_filter.1 hh).2
      simp only [G]
      rw [if_neg]
      rwa [unitPar_add_iff M h hh']
  have hshift : ∀ h, ∑ M, G (M + h) = ∑ M, G M := fun h =>
    Fintype.sum_equiv (Equiv.addRight h) _ _ (fun M => rfl)
  have h0 : (0 : Matrix (Fin n) (Fin n) F) ∈ Nfin := by
    have : Matrix.toLin' (0 : Matrix (Fin n) (Fin n) F) ∈ nilRad (headSub (F := F) a n) := by
      rw [map_zero]
      simp only [nilRad, Set.mem_setOf_eq, LinearMap.zero_apply]
      exact ⟨fun _ => Submodule.zero_mem _, fun _ _ => by trivial⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
  have hcard : (Nfin.card : ℂ) * ∑ M, G M = 0 := by
    calc (Nfin.card : ℂ) * ∑ M, G M = ∑ h ∈ Nfin, ∑ M, G M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ h ∈ Nfin, ∑ M, G (M + h) := Finset.sum_congr rfl fun h _ => (hshift h).symm
      _ = ∑ M, ∑ h ∈ Nfin, G (M + h) := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun M _ => fiber M
  have hne : (Nfin.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h0)
  rw [stepA]
  exact (mul_eq_zero.1 hcard).resolve_left hne
end GlobalTheory.Shin.PrimOrth
