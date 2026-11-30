-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.gradedJacquetMap_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:35.515787+00:00
-- url     : https://prove2.me/submissions/1c4bcb4a-fd0e-412c-8931-325ef388e07f

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_a1.hex_bc.Def_GroundTheory_AutomorphicForms_GeometricLemmaGraded
import Theorems.hex_c0.hex_53.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_apply
import Theorems.hex_fe.hex_df.Thm_GroundTheory_Automorphic_Parabolic_cellJacquet_eq_zero
import Theorems.hex_10.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_coe_cellJacquetMap_apply
import Theorems.hex_fb.hex_5d.Thm_GroundTheory_Automorphic_Parabolic_supportedIn_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (x : jacquetFiltration γ (σ := σ) Y)
    (hx : (x : JacquetModule F n γ (parabolicInd F n β σ)) ∈ jacquetFiltration γ (σ := σ)
      (Y \ doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F)) (blockUpper F n γ))) :
    gradedJacquetMap γ w σ hYo hCY hYQ x = 0 := by
  obtain ⟨g, hg, hgx⟩ := hx
  have hgY : g ∈ supportedIn σ Y := supportedIn_mono sdiff_subset hg
  have : x = jacquetSupported γ σ Y ⟨g, hgY⟩ := Subtype.ext hgx.symm
  rw [this, gradedJacquetMap_apply]
  apply Subtype.ext
  funext m
  rw [coe_cellJacquetMap_apply]
  exact cellJacquet_eq_zero σ hYo hCY hgY (fun c hc => hg c fun h => h.2 hc) m.2
end GroundTheory.Automorphic.Parabolic
