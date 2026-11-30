-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.step2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:18:58.477055+00:00
-- url     : https://prove2.me/submissions/d4a24924-5b0c-4014-a526-094f7535d4d9

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_43.hex_d3.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_InSum_mono
import Theorems.hex_8b.hex_de.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_polyAct_map
import Theorems.hex_e5.hex_b9.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_polyAct_shift
import Theorems.hex_3c.hex_00.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_inv_of_congr
import Theorems.hex_06.hex_e8.Thm_P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___C_1a8cabde682e
import Theorems.hex_ee.hex_94.Thm_P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___XN_2d7994de708d
import Theorems.hex_f2.hex_09.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_gamma_mem_latticeW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V₁ V₂ : Type} [AddCommGroup V₁]
  [Module (PowerSeries O) V₁] [AddCommGroup V₂] [Module (PowerSeries O) V₂]
  {L₁ : Lat B n V₁} {L₂ : Lat B n V₂} {h : LatHom L₁ L₂} {c : ZMod n} {ell : ℕ}
  {Λ : PowerSeries O} {r₁ r₂ : ℕ} {S₁ : LevelData L₁ c ell Λ r₁} {S₂ : LevelData L₂ c ell Λ r₂}
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (g : ℕ) (PP : Polynomial O) (hGX : B.GamX) (hGN : L₂.GamN c)
    (hP4c : L₂.GammaCongruentArc c ell Λ) (hEq : S₂.Equiv) (hK2 : S₂.K2iii) (hRD : S₂.RD g)
    (hK3 : S₂.K3a2 g PP) (hP4b : S₂.XMulIff) (w : V₂) (hwI : L₂.Ic c w) (hwW : w ∈ L₂.W c ell Λ) :
    ∃ x' : ↥(L₂.W c ell Λ), L₂.Ic c (x' : V₂) ∧
      (x' : V₂) - C (PP.eval 1) • w ∈ sm X (L₂.N c) ∧
      ∀ s < ell, InSum (S₂.Dc s) (S₂.Nb s) (S₂.loc s x') := by
  have hU := γ_XN L₂ c hGX hGN
  have hW := gamma_mem_latticeW L₂ c ell Λ hP4c
  let G := gW (L₂.γ c) (L₂.W c ell Λ) hW
  let x : ↥(L₂.W c ell Λ) := ⟨w, hwW⟩
  have hval : ((polyAct PP G x : ↥(L₂.W c ell Λ)) : V₂) = polyAct PP (L₂.γ c) w :=
    polyAct_map (L₂.W c ell Λ).subtype G (L₂.γ c) (fun _ => rfl) PP x
  have h2a : ((polyAct PP G x : ↥(L₂.W c ell Λ)) : V₂) - C (PP.eval 1) • w ∈ sm X (L₂.N c) := by
    rw [hval]; exact polyAct_shift (L₂.γ c) _ hU PP hwI
  refine ⟨polyAct PP G x, ?_, h2a, ?_⟩
  · exact inv_of_congr (L₂.γ c) _ hU (C (PP.eval 1)) (γ_C L₂ c _) hwI h2a
  · intro s hs
    have hG : ∀ v, S₂.loc s (G v) = S₂.gE s (S₂.loc s v) := fun v => hEq s hs v.1 v.2 _
    rw [polyAct_map (S₂.loc s) G (S₂.gE s) hG PP x]
    refine hK3 s hs _ (InSum.mono (hRD s hs).2 (hK2 s hs x ?_))
    have hm : ((G x - x : ↥(L₂.W c ell Λ)) : V₂) ∈ sm X (L₂.N c) := hwI
    have := ((hP4b (G x - x)).1 hm).2 s hs
    rwa [map_sub, hG] at this
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
