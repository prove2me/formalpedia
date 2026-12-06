-- Prove2me | solution 1 for GlobalTheory.BdryUnit.exists_eigenBasis_sameVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:46:59.550362+00:00
-- url     : https://prove2.me/submissions/413a5132-2994-40cd-b1d5-40d7e402a466

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenBasisSameVec
import Theorems.hex_c3.hex_12.Thm_GlobalTheory_BdryUnit_exists_eigEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open GlobalTheory GlobalTheory.BdryUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.BdryUnit
theorem _root_.solution (Y : Model Xo c (RingHom.id c.F)) {S : Type} [CommRing S] [Algebra c.F S]
    (y : FrPt Xo c S) (τ : E →+* ℂ) (n : ℕ) (hn : Dw.mult τ = n) :
    ∃ v : Fin n → (epsAt ((ptF y ≫ Y.jQ) ≫ pullback.fst _ _) ⟶ Y.t.G),
      IsEigenBasis Y.t.act _ (chr c τ (algebraMap c.F S)) v ∧
      ∀ i : Fin n, ∃ j : Fin (Dw.mult τ), (j : ℕ) = i ∧ SameVec Y y (y.u τ j) (v i).left := by
  subst hn
  obtain ⟨e₀, he₀, hb₀⟩ := exists_eigEquiv Y.m0.toSABMap.cart Y.m0.toSABMap.act (ptF y) y.x
    (pullback.lift_fst _ _ _).symm
  obtain ⟨e, he, hb⟩ := exists_eigEquiv Y.m.cart Y.m.act (ptF y) ((ptF y ≫ Y.jQ) ≫ pullback.fst _ _)
    (Category.assoc _ _ _)
  let u : Fin (Dw.mult τ) → (epsAt y.x ⟶ Xo.univ.t.G) := fun i => Over.homMk (y.u τ i) (y.tan τ i).1
  have hu : IsEigenBasis Xo.univ.t.act y.x (chr c τ (algebraMap c.F S)) u := by
    refine ⟨fun i => ⟨(y.tan τ i).2, fun a => y.eig τ i a⟩, fun w hw => ?_⟩
    refine (existsUnique_congr fun a => ⟨?_, ?_⟩).1 (y.basis τ w.left ⟨Over.w w, hw.1⟩ fun a => hw.2 a)
    · rintro ⟨u', h1, h2⟩
      exact ⟨u', h1, Over.OverMorphism.ext h2.symm⟩
    · rintro ⟨u', h1, h2⟩
      exact ⟨u', h1, congrArg (fun z => z.left) h2.symm⟩
  have hw := (hb₀ (chr c τ (algebraMap c.F S)) _ fun i => e₀.symm (u i)).2
    ((funext fun i => e₀.apply_symm_apply (u i) : (fun i => e₀ (e₀.symm (u i))) = u).symm ▸ hu)
  refine ⟨fun i => e (e₀.symm (u i)), (hb _ _ _).1 hw, fun i => ⟨i, rfl, (e₀.symm (u i)).left,
    ⟨Over.w _, (hw.1 i).1⟩, ?_, (he _).symm⟩⟩
  rw [← he₀, Equiv.apply_symm_apply]
  rfl
end GlobalTheory.BdryUnit
