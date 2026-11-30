-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.step4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:43:12.145374+00:00
-- url     : https://prove2.me/submissions/f1bfb509-34bb-4247-8fe5-c614190bc65b

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_8b.hex_de.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_polyAct_map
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
theorem _root_.solution (g : ℕ) (PP' : Polynomial O) (hP4c : L₁.GammaCongruentArc c ell Λ) (hEq : S₁.Equiv)
    (hK3 : S₁.K3a4 g PP') (hDc : S₁.DcFix) (hP4b : S₁.XMulIff) (z : ↥(L₁.W c ell Λ))
    (hz : ∀ s < ell, InSum (S₁.Dc s) (dv (B.p s ^ g) (S₁.Nl s)) (S₁.loc s z)) :
    polyAct PP' (L₁.γ c) (z : V₁) ∈ L₁.W c ell Λ ∧ L₁.Ic c (polyAct PP' (L₁.γ c) (z : V₁)) := by
  have hW := gamma_mem_latticeW L₁ c ell Λ hP4c
  let G := gW (L₁.γ c) (L₁.W c ell Λ) hW
  have hval : ((polyAct PP' G z : ↥(L₁.W c ell Λ)) : V₁) = polyAct PP' (L₁.γ c) z :=
    polyAct_map (L₁.W c ell Λ).subtype G (L₁.γ c) (fun _ => rfl) PP' z
  rw [← hval]
  refine ⟨(polyAct PP' G z).2, ?_⟩
  set zt := polyAct PP' G z with hzt
  have : ((G zt - zt : ↥(L₁.W c ell Λ)) : V₁) ∈ sm X (L₁.N c) := by
    refine (hP4b (G zt - zt)).2 ⟨hP4c zt zt.2, ?_⟩
    intro s hs
    have hG : ∀ v, S₁.loc s (G v) = S₁.gE s (S₁.loc s v) := fun v => hEq s hs v.1 v.2 _
    obtain ⟨d, hd, hm⟩ := hK3 s hs _ (hz s hs)
    rw [← polyAct_map (S₁.loc s) G (S₁.gE s) hG PP' z, ← hzt] at hm
    have e : S₁.loc s (G zt - zt) = S₁.gE s (S₁.loc s zt - d) - (S₁.loc s zt - d) := by
      rw [map_sub, hG, map_sub, (hDc s hs).1 d hd]; abel
    rw [e]
    exact (S₁.Nl s).sub_mem ((hDc s hs).2 _ hm) hm
  exact this
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
