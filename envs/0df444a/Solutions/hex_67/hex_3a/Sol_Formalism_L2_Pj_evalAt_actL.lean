-- Prove2me | solution 1 for Formalism.L2.Pj.evalAt_actL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:22.700046+00:00
-- url     : https://prove2.me/submissions/6006a46f-5d7d-4d21-8ab6-861ded20dcfe

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
section Abstract
variable {K : Type} [Field K] {ιB : Type}
variable (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type)
variable (mapR : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
  (S →ₐ[K] T) → pts S → pts T → Prop)
variable {pts mapR}
variable {borR : ∀ {S : Type} [CommRing S] [Algebra K S], (ιB → Sˣ) → pts S → pts S → Prop}
variable {G : Type} [Group G] {actR : ∀ {S : Type} [CommRing S] [Algebra K S], G → pts S → pts S → Prop}
private theorem evalAt_eq_lemma (hWD : EvalWD pts mapR) {f : Rules pts} (hf : IsNatural pts mapR f) {S : Type}
    [CommRing S] [Algebra K S] {w : pts S} (p : TRing K) (φ : p.R →ₐ[K] S) (y : pts p.R) (hy : mapR φ y w) :
    evalAt pts mapR f w = φ (f p y) := by
  have hF : FromTest pts mapR w := ⟨p, φ, y, hy⟩
  unfold evalAt
  rw [dif_pos hF]
  exact hWD f hf S _ _ _ _ _ _ w hF.choose_spec.choose_spec.choose_spec hy
end Abstract
section Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
end Frames
section ActBC
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F)
end ActBC
section Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
end Cusp
end Formalism.L2.Pj
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {K : Type} [Field K] {ιB : Type}
variable (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type)
variable (mapR : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
  (S →ₐ[K] T) → pts S → pts T → Prop)
variable {pts mapR}
variable {borR : ∀ {S : Type} [CommRing S] [Algebra K S], (ιB → Sˣ) → pts S → pts S → Prop}
variable {G : Type} [Group G] {actR : ∀ {S : Type} [CommRing S] [Algebra K S], G → pts S → pts S → Prop}
namespace Formalism.L2.Pj
theorem _root_.solution (hL : ActLaws pts mapR borR actR) (hWD : EvalWD pts mapR)
    (hTr : MapTransId pts mapR) (g : G) {f : Rules pts} (hf : IsNatural pts mapR f) {S : Type}
    [CommRing S] [Algebra K S] (y : pts S) :
    evalAt pts mapR (actL pts actR g f) y = evalAt pts mapR f (mvPt pts actR g y) := by
  have hm : ∀ (g' : G) {S : Type} [CommRing S] [Algebra K S] (y : pts S), actR g' y (mvPt pts actR g' y) := by
    intro g' S _ _ y
    unfold mvPt
    rw [dif_pos (hL.total g' S y)]
    exact (hL.total g' S y).choose_spec
  by_cases hF : FromTest pts mapR y
  · have hc := hF.choose_spec.choose_spec.choose_spec
    rw [evalAt_eq_lemma hWD hf _ _ _ (hL.nat g _ _ _ _ _ _ _ hc (hm g _) (hm g y))]
    unfold evalAt
    rw [dif_pos hF]
    rfl
  · have hmy : ¬ FromTest pts mapR (mvPt pts actR g y) := by
      rintro ⟨p, φ, z0, hz⟩
      apply hF
      have h1 := hL.nat g⁻¹ _ _ _ _ _ _ _ hz (hm g⁻¹ z0) (hm g⁻¹ (mvPt pts actR g y))
      have h2 := hL.mul g g⁻¹ _ _ _ _ (hm g y) (hm g⁻¹ (mvPt pts actR g y))
      first
        | rw [mul_inv_cancel] at h2
        | rw [mul_right_inv] at h2
      have h3 := hL.func 1 _ _ _ _ h2 (hL.one _ y)
      exact ⟨p, φ, _, hTr _ _ φ _ _ _ h1 h3⟩
    unfold evalAt
    rw [dif_neg hF, dif_neg hmy]
end Formalism.L2.Pj
