-- Prove2me | solution 1 for WeilConjectures.Etale.pullbackH_eq_zero_of_free_comp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:12:57.297701+00:00
-- url     : https://prove2.me/submissions/09869220-8ba8-430b-be9e-40b8c66408e1

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullbackH_eq_zero_of_free_comp_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.CohPb

namespace WeilConjectures.Etale

universe u

private lemma hom_bcTerm_ext {B : Scheme.{u}} (W : B.Etale) {Z : W.left.Etale}
    (a b : Z ⟶ (smallEtaleBaseChange W.hom).obj (termObj B)) : a = b := by
  have ha := MorphismProperty.Over.w a
  have hb := MorphismProperty.Over.w b
  have hab : a.left ≫ pullback.snd (termObj B).hom W.hom =
      b.left ≫ pullback.snd (termObj B).hom W.hom := ha.trans hb.symm
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · have hc : pullback.fst (termObj B).hom W.hom = pullback.snd (termObj B).hom W.hom ≫ W.hom := by
      rw [← pullback.condition]; exact (Category.comp_id _).symm
    rw [hc]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) hab)).trans
      (Category.assoc _ _ _)
  · exact hab

private def diagW {B : Scheme.{u}} (W : B.Etale) :
    termObj W.left ⟶ (smallEtaleBaseChange W.hom).obj W :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl)
    (pullback.lift_snd _ _ _) trivial

/-- Restriction of a class killed by the free sheaf map -/
theorem _root_.solution {B : Scheme.{u}} (W : B.Etale) (Λ : Ab.{u + 1})
    (q : ℕ) (e : SmallEtaleCohomology B (const B Λ) q)
    (h : (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology B)).map
        ((termIsTerminal B).from W))).comp
      ((Ext.mk₀ (freeSheafTerminalIso (smallEtaleSiteTopology B) (termIsTerminal B)).hom).comp
        e (zero_add q)) (zero_add q) = 0) :
    pullbackH W.hom Λ q e = 0 := by
  have h1 := (pbExt_naturality W.hom q (const B Λ) ((termIsTerminal B).from W)
    ((Ext.mk₀ (freeSheafTerminalIso (smallEtaleSiteTopology B) (termIsTerminal B)).hom).comp
        e (zero_add q))).symm
  erw [h, map_zero] at h1
  have hκ : IsIso (diagW W ≫ (smallEtaleBaseChange W.hom).map ((termIsTerminal B).from W)) :=
    ⟨⟨(termIsTerminal W.left).from _, (termIsTerminal W.left).hom_ext _ _,
      hom_bcTerm_ext W _ _⟩⟩
  have h2 : pbExt W.hom q (const B Λ) (termObj B)
      ((Ext.mk₀ (freeSheafTerminalIso (smallEtaleSiteTopology B) (termIsTerminal B)).hom).comp
        e (zero_add q)) = 0 := by
    have h3 : (Ext.mk₀ ((freeSheafFunctor _).map
        (diagW W ≫ (smallEtaleBaseChange W.hom).map ((termIsTerminal B).from W)))).comp
        (pbExt W.hom q (const B Λ) (termObj B)
          ((Ext.mk₀ (freeSheafTerminalIso (smallEtaleSiteTopology B) (termIsTerminal B)).hom).comp
            e (zero_add q))) (zero_add q) = 0 := by
      rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc]
      erw [h1]
      rw [Ext.comp_zero]
    have h4 := congrArg (fun z => (Ext.mk₀ ((freeSheafFunctor _).map
      (inv (diagW W ≫ (smallEtaleBaseChange W.hom).map ((termIsTerminal B).from W))))).comp z
      (zero_add q)) h3
    rw [Ext.comp_zero] at h4
    rwa [Ext.mk₀_comp_mk₀_assoc, ← CategoryTheory.Functor.map_comp,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp] at h4
  rw [pbExt_apply] at h2
  have h5 := congrArg (fun z => (Ext.mk₀ (pullbackFreeIso W.hom (termObj B)).hom).comp z
    (zero_add q)) h2
  simp only [Ext.comp_zero] at h5
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at h5
  have h6 := congrArg (fun z => (Ext.mk₀ ((smallEtalePullback W.hom).map
    (freeSheafTerminalIso (smallEtaleSiteTopology B) (termIsTerminal B)).inv)).comp z
    (zero_add q)) h5
  simp only [Ext.comp_zero] at h6
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp] at h6
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [h6, Ext.zero_comp, Ext.comp_zero]

end WeilConjectures.Etale
end

end
