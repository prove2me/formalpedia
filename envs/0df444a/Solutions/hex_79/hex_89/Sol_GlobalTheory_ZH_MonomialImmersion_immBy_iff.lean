-- Prove2me | solution 1 for GlobalTheory.ZH.MonomialImmersion.immBy_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:50.617415+00:00
-- url     : https://prove2.me/submissions/df879cdc-7603-44e1-bb5d-f0beeb4dae53

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_fe.hex_85.Thm_GlobalTheory_ZH_MonomialImmersion_laurent_const
import Theorems.hex_53.hex_9c.Thm_GlobalTheory_ZH_MonomialImmersion_closure_eq_top_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.MonomialImmersion
variable (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
namespace GlobalTheory.ZH.MonomialImmersion
theorem _root_.solution {J : Type} (a : J → X) (j₀ : J) (h₀ : a j₀ = 0) :
    ImmBy (torusFib k X).G.hom ((torusFib k X).H 1)
      (fun j => torusSec k X 1 (AddMonoidAlgebra.single (a j) 1)) {j₀} ↔
      AddSubmonoid.closure (Set.range a) = ⊤ := by
  let s : J → ((torusFib k X).H 1).Sec := fun j => torusSec k X 1 (AddMonoidAlgebra.single (a j) 1)
  have hs : ∀ j, (s j).f PUnit.unit = laurent k X (AddMonoidAlgebra.single (a j) 1) := fun _ => rfl
  have h1 : (s j₀).f PUnit.unit = 1 := by
    rw [hs, h₀]; exact map_one (laurent k X)
  have hW : Out.nonzeroLocus (s j₀) = ((torusFib k X).H 1).U PUnit.unit := by
    refine Eq.trans (@iSup_unique _ PUnit _ _ _) ?_
    show Scheme.basicOpen _ ((s j₀).f PUnit.unit) = _
    rw [h1]
    exact Scheme.basicOpen_of_isUnit _ isUnit_one
  have hq := (torusFib k X).D.q_affine
  have aux : ∀ W : (torusFib k X).G.left.Opens, W = ((torusFib k X).H 1).U PUnit.unit →
      ((IsAffineOpen W ∧ ∃ r : J → Γ((torusFib k X).G.left, W), (∀ j, IsRatio (s j) (s j₀) W (r j)) ∧
        Subring.closure (Set.range (constFn (torusFib k X).G.hom W) ∪ Set.range r) = ⊤) ↔
        AddSubmonoid.closure (Set.range a) = ⊤) := by
    rintro _ rfl
    have hr : ∀ j r, IsRatio (s j) (s j₀) (((torusFib k X).H 1).U PUnit.unit) r ↔ r = (s j).f PUnit.unit := by
      intro j r
      constructor
      · intro h
        have := h PUnit.unit
        rw [h1, map_one, _root_.mul_one] at this
        have e := congrArg (resG _ (le_inf le_rfl le_rfl : ((torusFib k X).H 1).U PUnit.unit ≤ _)) this
        have id : ∀ (U : (torusFib k X).G.left.Opens) (h : U ⊓ U ≤ U) (x : Γ((torusFib k X).G.left, U)),
            resG _ (le_inf le_rfl le_rfl : U ≤ U ⊓ U) (resG _ h x) = x := fun U h x => by
          rw [← CommRingCat.comp_apply, ← Functor.map_comp]
          exact congrArg (fun φ => CommRingCat.Hom.hom φ x) ((torusFib k X).G.left.presheaf.map_id _)
        rw [id, id] at e
        exact e.symm
      · rintro rfl ⟨⟩
        rw [h1, map_one, _root_.mul_one]
    have hcl : Subring.closure (Set.range (constFn (torusFib k X).G.hom (((torusFib k X).H 1).U PUnit.unit)) ∪
        Set.range fun j => (s j).f PUnit.unit) = ⊤ ↔ AddSubmonoid.closure (Set.range a) = ⊤ := by
      rw [← closure_eq_top_iff k X a]
      have e : (Set.range (constFn (torusFib k X).G.hom (((torusFib k X).H 1).U PUnit.unit)) ∪
          Set.range fun j => (s j).f PUnit.unit) = (laurent k X).toRingHom '' (Set.range (fun c : k =>
            (AddMonoidAlgebra.single 0 (constFn (𝟙 (Sp k)) ⊤ c) : AddMonoidAlgebra Γ(Sp k, ⊤) X)) ∪
              Set.range fun j => AddMonoidAlgebra.single (a j) 1) := by
        rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
        congr 2
        exact funext fun c => (laurent_const k X c).symm
      rw [e, ← RingHom.map_closure]
      constructor
      · intro h
        refine top_le_iff.1 fun x _ => ?_
        obtain ⟨y, hy, e'⟩ := h.ge (Subring.mem_top (laurent k X x))
        exact (laurent k X).injective e' ▸ hy
      · intro h
        rw [h]
        exact top_le_iff.1 fun x _ => ⟨(laurent k X).symm x, trivial, (laurent k X).apply_symm_apply x⟩
    constructor
    · rintro ⟨-, r, h₁, h₂⟩
      obtain rfl : r = fun j => (s j).f PUnit.unit := funext fun j => (hr j _).1 (h₁ j)
      exact hcl.1 h₂
    · exact fun h => ⟨((torusFib k X).aff PUnit.unit).preimage _, _, fun j => (hr j _).2 rfl, hcl.2 h⟩
  constructor
  · exact fun h => (aux _ hW).1 (h.2 j₀ rfl)
  · refine fun h => ⟨?_, ?_⟩
    · exact top_le_iff.1 (le_iSup₂_of_le j₀ rfl (hW.ge.trans' fun _ _ => trivial))
    · rintro _ rfl
      exact (aux _ hW).2 h
end GlobalTheory.ZH.MonomialImmersion
