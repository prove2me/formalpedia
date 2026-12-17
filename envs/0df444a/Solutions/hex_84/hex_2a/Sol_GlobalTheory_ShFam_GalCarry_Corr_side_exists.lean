-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.Corr.side_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:29:18.791574+00:00
-- url     : https://prove2.me/submissions/04ee5844-8720-4117-85e9-7d1075615740

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
import Definitions.hex_ea.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointLiftStatement
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointRelationStatement
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeLiftUniqueClosedPointStatement
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendGenericPointMorphismOfStalksStatement
import Definitions.hex_64.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointRelationOfMorphismStatement
import Definitions.hex_29.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrespondenceStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_7f.Thm_GlobalTheory_T_extend_generic_point_morphism_of_stalks
import Theorems.hex_19.hex_a8.Thm_GlobalTheory_T_generic_point_relation_of_morphism
import Theorems.hex_ab.hex_28.Thm_GlobalTheory_T_side_generic_point_lift
import Theorems.hex_b7.hex_05.Thm_GlobalTheory_T_side_generic_point_relation
import Theorems.hex_c6.hex_e6.Thm_GlobalTheory_T_valuative_lift_unique_closed_point
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
namespace GlobalTheory.ShFam.GalCarry.Corr
theorem _root_.solution {F : Type} [Field F] [CharZero F] {I I' : Type} {Y : I → Var F} {Y' : I' → Var F}
    (Rel : ∀ (K : Type) [Field K] (i : I) (i' : I'), (Sp K ⟶ (Y i).X) → (Sp K ⟶ (Y' i').X) → Prop) (h : Side Y Y' Rel) (i : I) :
    ∃ (i' : I') (φ : (Y i).X ⟶ (Y' i').X), φ ≫ (Y' i').str = (Y i).str ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (p : Sp K ⟶ (Y i).X), Rel K i i' p (p ≫ φ) := by
  obtain ⟨i', p', hp's, hrel⟩ := GlobalTheory.T.side_generic_point_lift F I I' Y Y' Rel h i
  have hloc : ∀ y : (Y i).X, ∃ l : Sp ((Y i).X.presheaf.stalk y) ⟶ (Y' i').X,
      spMap (algebraMap ((Y i).X.presheaf.stalk y) (Y i).Fn) ≫ l = p' := fun y =>
    GlobalTheory.T.valuative_lift_unique_closed_point F (Y i) (Y' i') p' hp's y (GlobalTheory.T.side_generic_point_relation F I I' Y Y' Rel h i i' p' hrel y)
  obtain ⟨φ, hφ, hφs⟩ := GlobalTheory.T.extend_generic_point_morphism_of_stalks F (Y i) (Y' i') p' hp's hloc
  subst hφ
  exact ⟨i', φ, hφs, GlobalTheory.T.generic_point_relation_of_morphism F I I' Y Y' Rel h i i' φ hφs hrel⟩
end GlobalTheory.ShFam.GalCarry.Corr
