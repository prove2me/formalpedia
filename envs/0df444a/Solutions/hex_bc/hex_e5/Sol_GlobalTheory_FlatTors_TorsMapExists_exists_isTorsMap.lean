-- Prove2me | solution 1 for GlobalTheory.FlatTors.TorsMapExists.exists_isTorsMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:18.065508+00:00
-- url     : https://prove2.me/submissions/195ca443-c2ba-48c5-b892-18f4b1c2d189

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_f0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentativeStatement
import Definitions.hex_9a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImageStatement
import Definitions.hex_54.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsTorsMap
import Theorems.hex_aa.hex_f7.Thm_GlobalTheory_FlatTors_TorsMapExists_pairF_trans
import Theorems.hex_52.hex_2f.Thm_GlobalTheory_FlatTors_TorsMapExists_pair_trans
import Theorems.hex_52.hex_b3.Thm_GlobalTheory_T_exists_torsion_hom_image
import Theorems.hex_26.hex_06.Thm_GlobalTheory_T_exists_torsion_pair_representative
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsMapExists
open ReciprocityTheory.ChartRestriction.G.DVR
theorem solution :
    AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∃ f, IsTorsMap P ψW k f := by
  intro E _ _ _ H R _ _ _ _ hR t P W hW hp ψW k hk
  choose N p₀ hN using GlobalTheory.T.exists_torsion_pair_representative E H R hR t P W hW hp ψW k hk
  choose v hv hvF using fun y => GlobalTheory.T.exists_torsion_hom_image E H R hR t P W hW hp ψW k hk y (N y) (p₀ y) (hN y)
  choose c hc hu using fun y => (hN y).2.2.2
  have key : ∀ y T (p : QkPtW P.D.toPre W ψW k T) (hy : p.y = y),
      (Over.map W.ι).map (c p.y T p rfl) ≫ v p.y = (Over.map W.ι).map (c y T p hy) ≫ v y := by
    intro y T p hy
    subst hy
    rfl
  refine ⟨fun T p => (Over.map W.ι).map (c p.y T p rfl) ≫ v p.y, fun T p => ?_, fun T T' h p p' hh => ?_,
    fun F _ _ _ T x hx p q hq => ?_⟩
  · rw [← MonObj.comp_pow, hv, MonObj.comp_one]
  · have := hu p.y T' p' hh.1 (h ≫ c p.y T p rfl) (pair_trans (hc p.y T p rfl) hh)
    refine (key p.y T' p' hh.1).trans ?_
    rw [← this, Functor.map_comp, Category.assoc]
  · have e : (c p.y T p rfl).left ≫ (overW W (N p.y)).hom = (overW W T).hom :=
      Over.w ((Over.map W.ι).map (c p.y T p rfl))
    have hx' : OverGen F (overW W (N p.y)) (x ≫ (c p.y T p rfl).left) :=
      (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) e).trans hx)
    have := hvF p.y F (x ≫ (c p.y T p rfl).left) hx' q (pairF_trans (hc p.y T p rfl) hq)
    rw [Category.assoc] at this
    exact this
