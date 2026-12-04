-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.isMotiveOf_remark
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:08:04.067574+00:00
-- url     : https://prove2.me/submissions/946c3cd8-67d4-4402-946d-5ba4d9ce794b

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
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_TorusExt_equiv_qkShift
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (c : Coeff l) (K : Type) [Field K] (bF : c.F →+* K) (a : ArcIn Dw l (RingHom.id c.F) K bF) (σ : K →+* ℂ) (r : ℕ) (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) (ξ : Fin r → E) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (P₀ : (Fin r → E) → Fin g → ℂ) (t : Dw.La → X.Λ) (y : X.Λ →ₗ[𝓞 E] a.D₀.X) (ex : letI := GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.fracAlg σ; (Fin g → ℂ) → Out.GtPtF a.D₀ ℂ), GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.IsMotiveOf a σ X ξ ty P₀ t y ex → (∀ v w, P₀ (v + w) = P₀ v + P₀ w) → ∀ t' : Dw.La → X.Λ, (∀ v, ∃ w : X.Λ, t' v = t v + l.A • w) → (∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), ∃ w : X.Λ, t' v = t v + l.M • w) → GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.IsMotiveOf a σ X ξ ty P₀ t' y ex := by
  intro E _ _ _ H Dw l c K _ bF a σ r X ξ g ty P₀ t y ex h hP t' c1 c2
  letI := SemisimplePairingSeparation.fracAlg σ
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13⟩ := h
  let Q : (Fin r → E) →+ (Fin g → ℂ) := AddMonoidHom.mk' P₀ hP
  have key : ∀ (k : ℕ) (_ : k ≠ 0) (u w : X.Λ) (q : Out.QkPt a.D₀ ℂ k), q.y = y u → q.g = ex ((k : ℂ)⁻¹ • P₀ u) →
      ∃ q₂ : Out.QkPt a.D₀ ℂ k, q₂.y = y (u + k • w) ∧ q₂.g = ex ((k : ℂ)⁻¹ • P₀ (u + k • w : X.Λ)) ∧
        Out.QkPt.Equiv a.D₀ ℂ q₂ q := fun k hk u w q h1 h2 => by
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e : (k : ℂ)⁻¹ • P₀ (u + k • w : X.Λ) = (k : ℂ)⁻¹ • P₀ u + P₀ w := by
      have : P₀ (u + k • w : X.Λ) = P₀ u + k • P₀ w := by
        show Q ((u : Fin r → E) + k • (w : Fin r → E)) = Q u + k • Q w
        rw [map_add, map_nsmul]
      rw [this, smul_add, ← Nat.cast_smul_eq_nsmul ℂ k (P₀ w), smul_smul, inv_mul_cancel₀ hk', one_smul]
    refine ⟨TorusExt.qkShift a.bimult q (y w), ?_, ?_,
      TorusExt.equiv_symm a.bimult (TorusExt.equiv_qkShift a.bimult q (y w))⟩
    · show q.y + k • y w = _
      rw [map_add, map_nsmul, h1]
    · rw [e]
      refine Eq.symm (((TorusExt.isAdd_iff_eq _ _ _).1 (m3 _ _)).trans ?_)
      rw [← h2, (TorusExt.isIota_iff_eq a.bimult _ _).1 (m9 w)]
      rfl
  refine ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨q, h1, h2, h3⟩ := m12 v
    obtain ⟨w, hw⟩ := c1 v
    obtain ⟨q₂, a1, a2, a3⟩ := key _ l.A_pos.ne' _ w q h1 h2
    rw [hw]
    exact ⟨q₂, a1, a2, fun q' hq => TorusExt.equiv_trans a.bimult a3 (h3 q' hq)⟩
  · obtain ⟨q, h1, h2, h3⟩ := m13 v hv
    obtain ⟨w, hw⟩ := c2 v hv
    obtain ⟨q₂, a1, a2, a3⟩ := key _ (by have := l.three_le; omega) _ w q h1 h2
    rw [hw]
    exact ⟨q₂, a1, a2, fun q' hq => TorusExt.equiv_trans a.bimult a3 (h3 q' hq)⟩
end GlobalTheory.CuspFamilyCompare
