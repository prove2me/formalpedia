-- Prove2me | solution 1 for LateralTheory.KummerTheory.NatLESPf.exact_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:32:20.734738+00:00
-- url     : https://prove2.me/submissions/68ee4e06-399e-4256-8654-ba7209034a8d

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_aa.hex_91.Def_Development_EtaleCohomology_KummerTheory_NatLESPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex Pretriangulated GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.NatLESPf
open LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.NatLESPf
theorem _root_.solution {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] (eA : A ≃+ A') (eB : B ≃+ B') (eC : C ≃+ C')
    (f : A → B) (g : B → C) (f' : A' → B') (g' : B' → C')
    (hf : ∀ x, eB (f x) = f' (eA x)) (hg : ∀ x, eC (g x) = g' (eB x)) (h : Function.Exact f' g') :
    Function.Exact f g := by
  intro y
  constructor
  · intro hy
    have : g' (eB y) = 0 := by rw [← hg, hy, map_zero]
    obtain ⟨x', hx'⟩ := (h (eB y)).1 this
    refine ⟨eA.symm x', eB.injective ?_⟩
    rw [hf, AddEquiv.apply_symm_apply, hx']
  · rintro ⟨x, rfl⟩
    apply eC.injective
    rw [hg, hf, map_zero]
    exact (h _).2 ⟨_, rfl⟩
end LateralTheory.KummerTheory.NatLESPf
