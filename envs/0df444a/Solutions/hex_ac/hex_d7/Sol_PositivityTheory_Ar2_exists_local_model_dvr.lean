-- Prove2me | solution 1 for PositivityTheory.Ar2.exists_local_model_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:49.82855+00:00
-- url     : https://prove2.me/submissions/1a3aeb34-0024-444d-8251-9f273edbc579

import Mathlib
import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_63.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingValuationSubringStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_89.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PartIHolds
import Definitions.hex_1a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliSchemesExist
import Definitions.hex_76.hex_66.Def_Development_WeilBound_CoreStatements_LocalModelCharts_ExistsLocalModelDvr
import Theorems.hex_30.hex_54.Thm_PositivityTheory_Ar2_LocalDVRModel_frac_of_val
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_69.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Top_partI_holds
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_T_padic_embedding_discrete_valuation_ring
import Theorems.hex_a4.hex_04.Thm_GlobalTheory_T_padic_embedding_valuation_subring
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
namespace PositivityTheory.Ar2
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (p : Nat.Primes) (κ : c.F →+* ℂ_[p]), 1 ≤ D.p + D.q → l.GoodAt p → ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (β : O →+* c.F) (Y : Model Xo c β), FracBase β ∧ (∀ x : c.F, ‖κ x‖ ≤ 1 ↔ x ∈ β.range) ∧ Y.SplitFibres ∧ Y.N3 := by
  intro E _ _ _ H D l Xo c p κ hpq hgood
  classical
  haveI : FiniteDimensional ℚ c.F := c.fin
  haveI : NumberField c.F := { to_charZero := inferInstance, to_finiteDimensional := c.fin }
  obtain ⟨W, hWp, hW⟩ := GlobalTheory.T.padic_embedding_valuation_subring c.F p κ
  obtain ⟨V, hDVR, hVn, -, -⟩ := GlobalTheory.T.padic_embedding_discrete_valuation_ring c.F p κ
  have hVeq : c.V W = V := by
    ext x
    rw [← hVn x, hW x]
    rfl
  haveI : IsDiscreteValuationRing (c.V W) := hVeq ▸ hDVR
  let Xf : (l' : Level H) → Moduli D l' := fun l' =>
    if h : l = l' then h ▸ Xo else Classical.choice (GlobalTheory.Moduli.moduli_scheme_exists E H D l' hpq)
  have hX : Xf l = Xo := dif_pos rfl
  obtain ⟨Y, hY, -⟩ := GlobalTheory.CompanionTheory.Ar.Top.partI_holds.2 E H D hpq Xf
  have key : ∀ X' : Moduli D l, X' = Xo →
      (∃ Y' : Model X' c (c.V W).subtype, Y'.SplitFibres ∧ Y'.N3) →
      ∃ Y' : Model Xo c (c.V W).subtype, Y'.SplitFibres ∧ Y'.N3 := by
    rintro X' rfl h
    exact h
  let i : Idx H p := ⟨l, c, hgood⟩
  have hi := (hY p W p.2 hWp).2 i
  obtain ⟨Y', hS, hN⟩ := key (Xf l) hX ⟨Y p W p.2 hWp i, hi.1, hi.2.1⟩
  refine ⟨c.V W, inferInstance, inferInstance, inferInstance, (c.V W).subtype, Y', ?_, ?_, hS, hN⟩
  · exact ⟨Subtype.val_injective, inferInstance, fun x => LocalDVRModel.frac_of_val (c.V W) x⟩
  · intro x
    constructor
    · intro h
      exact ⟨⟨x, (hW x).mp h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (hW _).mpr y.2
end PositivityTheory.Ar2
