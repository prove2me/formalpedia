-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CocCls.uq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:34:29.31292+00:00
-- url     : https://prove2.me/submissions/394bb846-7ce1-4312-9986-9cefb103da47

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerLogMultiplicativeStatement
import Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
variable {X : Scheme.{0}} (D : E.LineData X)
variable {A A' : Type} [CommRing A] [CommRing A']
namespace GlobalTheory.CompanionTheory.CocCls
theorem _root_.solution (f : A →+* A') (a b : Spec (CommRingCat.of A) ⟶ D.Y) (h : a ≫ D.f = b ≫ D.f)
    (h' : (Spec.map (CommRingCat.ofHom f) ≫ a) ≫ D.f = (Spec.map (CommRingCat.ofHom f) ≫ b) ≫ D.f) :
    uq D (Spec.map (CommRingCat.ofHom f) ≫ a) (Spec.map (CommRingCat.ofHom f) ≫ b) h' =
      Units.map f.toMonoidHom (uq D a b h) := by
  have e := D.nat (Spec.map (CommRingCat.ofHom f)) a b h
  ext
  change (Scheme.ΓSpecIso (CommRingCat.of A')).hom.hom (D.u _ _ h').val =
    f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (D.u a b h).val)
  rw [e]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) _
end GlobalTheory.CompanionTheory.CocCls
