-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.cross_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:18:36.012485+00:00
-- url     : https://prove2.me/submissions/f67b0bb7-9c2f-41d0-a05e-2208b4affe35

import Definitions.hex_e0.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemFinsetInf
import Definitions.hex_54.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGen
import Definitions.hex_4b.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RValue
import Definitions.hex_f2.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecZeroOfThickZero
import Definitions.hex_7c.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_CrossGlobal
import Theorems.hex_46.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cross_global_of
import Theorems.hex_6b.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cross_vanish


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hLaws : Laws) (hL4 : Laws4) {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {H : Geo.Tor.Host E} {t : Geo.Tor.SAB H (Spec (CommRingCat.of V))} (P : Geo.Tor.PELUnif (maximalIdeal V) t)
    (a : NumberField.RingOfIntegers E) (N : ℕ)
    (hN : letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) (hN0 : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin 2 → P.U.SecK k) (F : Fin 2 → Fam P.D.toPre (FractionRing V) k) (hs : ∀ i, P.U.Expands k (s i) (F i))
    (s'' : Fin 2 → P.U.SecK (k * N)) (F'' : Fin 2 → Fam P.D.toPre (FractionRing V) (k * N))
    (hs'' : ∀ i, P.U.Expands (k * N) (s'' i) (F'' i))
    (hPA : letI := H.starRing; ∀ i, PullAl P.D (FractionRing V) P.oD a k N (F i) (F'' i)) :
    ∀ j, (mulSec P.U.LG.L _ _ _ _ (s'' 0) (pullSec P.U.LG.L _ _ (s 1) (endK (t.act.act a)))).f j =
      (mulSec P.U.LG.L _ _ _ _ (s'' 1) (pullSec P.U.LG.L _ _ (s 0) (endK (t.act.act a)))).f j := by
  letI := H.starRing
  exact cross_global_of hLaws P a N hN hN0
    (fun e X hX uR huR huR0 hinj σ'' τ f'' f h'' hf hrel hoff =>
      cross_vanish hL4 P a k N e X hX uR huR huR0 hinj σ'' τ f'' f h'' hf hrel hoff)
    s F hs s'' F'' hs'' hPA
end ReciprocityTheory.ChartRestriction.G.DVR
