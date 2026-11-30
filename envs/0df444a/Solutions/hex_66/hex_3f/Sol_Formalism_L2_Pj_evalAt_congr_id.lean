-- Prove2me | solution 1 for Formalism.L2.Pj.evalAt_congr_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:59:04.366129+00:00
-- url     : https://prove2.me/submissions/1b4435f5-8cd2-442b-a919-12cd4bd01730

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Theorems.hex_05.hex_da.Thm_Formalism_L2_Pj_fromTest_of_id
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
theorem _root_.solution (hWD : EvalWD pts mapR) (hTr : MapTransId pts mapR) {f : Rules pts}
    (hf : IsNatural pts mapR f) {S : Type} [CommRing S] [Algebra K S] {z w : pts S}
    (h₁ : mapR (AlgHom.id K S) z w) (h₂ : mapR (AlgHom.id K S) w z) :
    evalAt pts mapR f z = evalAt pts mapR f w := by
  by_cases hz : FromTest pts mapR z
  · obtain ⟨p, φ, y, hy⟩ := hz
    rw [evalAt_eq_lemma hWD hf p φ y hy, evalAt_eq_lemma hWD hf p φ y (hTr _ _ φ y z w hy h₁)]
  · have hw : ¬ FromTest pts mapR w := fun hw' => hz (fromTest_of_id hTr h₂ hw')
    unfold evalAt
    rw [dif_neg hz, dif_neg hw]
end Formalism.L2.Pj
