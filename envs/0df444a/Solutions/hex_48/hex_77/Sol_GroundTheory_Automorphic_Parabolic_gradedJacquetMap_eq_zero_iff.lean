-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.gradedJacquetMap_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:44:33.215257+00:00
-- url     : https://prove2.me/submissions/9982c317-b5b3-4c5a-9c49-0eead4758872

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_a1.hex_bc.Def_GroundTheory_AutomorphicForms_GeometricLemmaGraded
import Theorems.hex_c0.hex_53.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_apply
import Theorems.hex_b2.hex_3d.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_eq_zero_of_mem
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_10.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_coe_cellJacquetMap_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
  (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution
    (hker : ∀ f : parabolicIndSpace F n β σ, f ∈ supportedIn σ Y →
      (∀ m ∈ levi F n γ, cellJacquet γ w σ f m = 0) →
      ∃ g : parabolicIndSpace F n β σ, g ∈ supportedIn σ (Y \ doubleCoset (permGL F w)
        (blockUpper F n β : Set (GL (Fin n) F)) (blockUpper F n γ)) ∧
        f - g ∈ Representation.Coinvariants.ker
          ((parabolicInd F n β σ).comp (unipotentRadical F n γ).subtype))
    (x : jacquetFiltration γ (σ := σ) Y) :
    gradedJacquetMap γ w σ hYo hCY hYQ x = 0 ↔
      (x : JacquetModule F n γ (parabolicInd F n β σ)) ∈ jacquetFiltration γ (σ := σ)
        (Y \ doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F)) (blockUpper F n γ)) := by
  refine ⟨fun h0 => ?_, gradedJacquetMap_eq_zero_of_mem σ hYo hCY hYQ x⟩
  obtain ⟨f, rfl⟩ := jacquetSupported_surjective (γ := γ) σ Y x
  rw [gradedJacquetMap_apply] at h0
  have hz : ∀ m ∈ levi F n γ, cellJacquet γ w σ (f : parabolicIndSpace F n β σ) m = 0 := by
    intro m hm
    have := congrArg (fun φ : indSpace (cellLeviSub F β γ w) (cellInducing β γ w σ) =>
      φ.1 ⟨m, hm⟩) h0
    simpa only [coe_cellJacquetMap_apply, ZeroMemClass.coe_zero, Pi.zero_apply] using this
  obtain ⟨g, hg, hfg⟩ := hker f f.2 hz
  refine ⟨g, hg, ?_⟩
  show Representation.Coinvariants.mk _ g = Representation.Coinvariants.mk _ (f : parabolicIndSpace F n β σ)
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact (Representation.Coinvariants.mk_eq_zero _).2 hfg
end GroundTheory.Automorphic.Parabolic
