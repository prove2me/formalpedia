-- Prove2me | solution 1 for WeilConjectures.Etale.equivZero_pullbackCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:07.405806+00:00
-- url     : https://prove2.me/submissions/2a271337-d2a8-4057-a21e-e684a7fe78e3

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.equivZero_pullbackCoeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

/-- Pullback in degree zero is restriction of sections -/
theorem _root_.solution {F : SmallEtaleAbelianSheaf Y} {G : SmallEtaleAbelianSheaf Y'}
    (β : F ⟶ (smallEtalePushforward g).obj G) {T : SmallEtaleSite Y} (hT : IsTerminal T)
    {T' : SmallEtaleSite Y'} (hT' : IsTerminal T') (u : T' ⟶ (smallEtaleBaseChange g).obj T)
    (e : F.H 0) :
    Sheaf.H.equiv₀ G hT' (pullbackCoeff g β 0 e) =
      G.obj.map u.op (β.hom.app (op T) (Sheaf.H.equiv₀ F hT e)) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
  have hpc : pullbackCoeff g β 0 (Ext.mk₀ f) =
      Ext.mk₀ ((constIso g (AddCommGrpCat.of (ULift ℤ))).inv ≫ (smallEtalePullback g).map f ≫
        flat g β) := by
    simp [pullbackCoeff, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rw [hpc, equiv₀_mk₀, equiv₀_mk₀, constAdj_homEquiv_of, constAdj_homEquiv_of,
    homEquiv_constIso_inv, Adjunction.homEquiv_naturality_left, flat, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right]
  rw [constAdj_homEquiv_of hT]
  have hterm : IsTerminal ((smallEtaleBaseChange g).obj (⊤_ SmallEtaleSite Y)) :=
    terminalIsTerminal.isTerminalObj (smallEtaleBaseChange g) _
  have hmor : ((sheafSections (smallEtaleSiteTopology Y) Ab).obj (op (⊤_ SmallEtaleSite Y))).map β ≫
      (smallEtalePushforwardTerminalSectionsIso g).hom.app G ≫
        G.obj.map (terminal.from (⊤_ SmallEtaleSite Y')).op ≫ G.obj.map (terminal.from T').op =
      F.obj.map (terminal.from T).op ≫ β.hom.app (op T) ≫ G.obj.map u.op := by
    rw [← Category.assoc (F.obj.map _)]
    erw [β.hom.naturality]
    have key : G.obj.map (PreservesTerminal.iso (smallEtaleBaseChange g)).inv.op ≫
        G.obj.map (terminal.from (⊤_ SmallEtaleSite Y')).op ≫ G.obj.map (terminal.from T').op =
        G.obj.map ((smallEtaleBaseChange g).map (terminal.from T)).op ≫ G.obj.map u.op := by
      rw [← G.obj.map_comp, ← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp, ← op_comp]
      congr 2
      exact hterm.hom_ext _ _
    exact (congrArg (β.hom.app (op (⊤_ SmallEtaleSite Y)) ≫ ·) key).trans (Category.assoc _ _ _).symm
  simp only [Category.assoc] at hmor ⊢
  rw [hmor]
  rfl

end WeilConjectures.Etale
end

end
