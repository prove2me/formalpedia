-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.cohOn_pull_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:39:57.999427+00:00
-- url     : https://prove2.me/submissions/836fe9b6-b343-4f2a-962e-de308f52324b

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {X Y : Scheme.{0}} {R : Type} [CommRing R] [Algebra R Γ(X, ⊤)]
    [Algebra R Γ(Y, ⊤)] {a b : Y ⟶ X} (e : a = b)
    (ha : ∀ r, a.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) (RingHom.id R r))
    (hb : ∀ r, b.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) (RingHom.id R r))
    {F : X.Modules} {G : Y.Modules} (φ : F ⟶ (Scheme.Modules.pushforward a).obj G)
    {V : X.Opens} {W : Y.Opens} (h : W ≤ a ⁻¹ᵁ V) (h' : W ≤ b ⁻¹ᵁ V) (n : ℕ) (x : cohOn F V n) :
    cohOn.pull ha φ h n x =
      cohOn.pull hb (φ ≫ (Scheme.Modules.pushforwardCongr e).hom.app G) h' n x := by
  subst e
  have : (Scheme.Modules.pushforwardCongr (rfl : a = a)).hom.app G = 𝟙 _ := by
    ext U : 1
    exact G.presheaf.map_id _
  rw [this, Category.comp_id]
end GlobalTheory.HodgeCoh
