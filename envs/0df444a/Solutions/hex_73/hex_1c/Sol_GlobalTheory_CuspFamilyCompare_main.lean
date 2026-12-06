-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:53:15.772585+00:00
-- url     : https://prove2.me/submissions/08c5f933-d932-4e91-83c4-cab8c3b2d484

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_63.hex_68.Thm_GlobalTheory_CuspFamilyCompare_hasMember_of_tied
import Theorems.hex_2a.hex_7b.Thm_GlobalTheory_CuspFamilyCompare_inFamily_iff
import Theorems.hex_67.hex_7d.Thm_GlobalTheory_CuspFamilyCompare_inputExists_of_memberExists
import Theorems.hex_2f.hex_ce.Thm_GlobalTheory_CuspFamilyCompare_memberExists_of_existsMember
import Theorems.hex_f9.hex_a8.Thm_GlobalTheory_CuspFamilyCompare_modelsExist
import Theorems.hex_42.hex_d6.Thm_GlobalTheory_CuspFamilyCompare_realized_of_memberExists
import Theorems.hex_09.hex_6d.Thm_GlobalTheory_CuspFamilyCompare_tied_of_hasMember
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MonomialNorms_realized_of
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
variable {D : D7} {T : Core D} {j : ℕ}
theorem solution (h1 : Out.Laws) (h2 : Out.Laws2) :
    (∀ (D : D7) (T : Core D) (j n' : ℕ) (La c₁ : ℝ) (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra T.Q.c.F K₁]
      (d : ArcDatumAt T j K₁), MonomialNorms.InFamily T j n' La c₁ K₁ d ↔ SemisimplePairingSeparation.InFam n' La c₁ d) ∧
    (∀ (D : D7) (T : Core D) (j n' : ℕ) (La c₁ : ℝ) (Wp : ValuationSubring ℂ)
      (Y : Model (T.Q.Xo j) T.Q.c (T.Q.c.V Wp).subtype) (σ : T.Q.c.F →+* ℂ) (k : (T.U j σ).Comp)
      (x : ((T.U j σ).X k).dom) (ξ : Fin D.R.r → D.host.E) (ν : ((T.U j σ).X k).Ψ → ℝ)
      (lam : Fin (D.R.r - 2) → Fin D.R.r → D.host.E), IsUnf (T.U j σ) →
      (MonomialNorms.HasTiedMember n' La c₁ Wp Y k x ξ ν lam ↔ HasMember n' La c₁ Wp Y k x ξ ν lam)) ∧
    (MonomialNorms.ExistsMemberOfCuspData ↔ ∀ (D : D7) (T : Core D) (j : ℕ), SemisimplePairingSeparation.MemberExists T j) ∧
    (SemisimplePairingSeparation.CuspFamilySt → MonomialNorms.ExistsMemberOfCuspData) ∧
    (N1ab → PartI → (MonomialNorms.ExistsMemberOfCuspData ↔ SemisimplePairingSeparation.CuspFamilySt)) ∧
    (N1ab → PartI → MonomialNorms.SupportSt → MonomialNorms.ExistsMemberSt → SemisimplePairingSeparation.CuspFamilySt) := by
  have a : SemisimplePairingSeparation.CuspFamilySt → MonomialNorms.ExistsMemberOfCuspData := fun h =>
    realized_of_memberExists h1 h2 fun D T j => (h D T j).2
  have b : ModelsExist → MonomialNorms.ExistsMemberOfCuspData → SemisimplePairingSeparation.CuspFamilySt := fun hY h D T j =>
    ⟨inputExists_of_memberExists (hY D T j) (memberExists_of_existsMember h D T j), memberExists_of_existsMember h D T j⟩
  exact ⟨fun _ _ _ _ _ _ K₁ _ _ _ d => inFamily_iff h1 h2 K₁ d,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU => ⟨hasMember_of_tied hU, tied_of_hasMember h1 h2 hU⟩,
    ⟨memberExists_of_existsMember, realized_of_memberExists h1 h2⟩, a, fun hN hP => ⟨b (modelsExist hN hP), a⟩,
    fun hN hP hs h => b (modelsExist hN hP) (MonomialNorms.realized_of h hs)⟩
