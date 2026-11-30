-- Prove2me | solution 1 for GlobalTheory.LineFinite.relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:39:39.803964+00:00
-- url     : https://prove2.me/submissions/eee02a10-0e13-4d23-bab3-97bdd15407d4

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_LineFinite_mem_nonzeroLocus_iff
import Theorems.hex_a5.hex_39.Thm_GlobalTheory_LineFinite_valT_coords
import Theorems.hex_f2.hex_0e.Thm_GlobalTheory_LineFinite_exists_chart_pt
import Theorems.hex_f1.hex_4f.Thm_GlobalTheory_LineFinite_exists_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
import Theorems.hex_33.hex_50.Thm_GlobalTheory_KeyKa_KoszulCx_valH_cst
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_4a.hex_ef.Thm_GlobalTheory_SqZero_exists_chart_pt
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.LineFinite
variable {k K : Type} [Field k] [Field K] {x : KeyIn k} {x' : KeyIn K} {f : k →+* K} {φ : x'.P.A.left ⟶ x.P.A.left}
  {w : LB.Iso x'.P.L (x.P.L.pull φ)}
namespace GlobalTheory.LineFinite
theorem _root_.solution {n N : ℕ} {b : Fin N → RR x n} {b' : Fin N → RR x' n} (hb : ∀ j, SecVia x' x φ w (b' j) (b j))
    {s : RR x n} {σ s₀ s₁ : RR x' n} (hs : SecVia x' x φ w s₀ s) {T : Fin N → K} (hT : Coords x' b' T s₁.f) {t : K}
    (hσ : ∀ c, (show Γ(x'.P.A.left, x'.P.L.U c) from σ.f c) =
      AbLaw.cst x'.P.A.hom _ (1 - t) * (show Γ(x'.P.A.left, x'.P.L.U c) from s₀.f c) +
        AbLaw.cst x'.P.A.hom _ t * (show Γ(x'.P.A.left, x'.P.L.U c) from s₁.f c))
    (z : Pt x) (z' : Pt x') (hz : z'.left ≫ φ = spMap f ≫ z.left) (c : x.P.L.ι) (h : ⊤ ≤ z.left ⁻¹ᵁ x.P.L.U c)
    (q : Sp K) (h0 : z'.left q ∉ Out.nonzeroLocus σ) :
    (1 - t) * f (valT (T := k) z.left (x.P.L.U c) (s.f c)) +
      t * ∑ j, T j * f (valT (T := k) z.left (x.P.L.U c) ((b j).f c)) = 0 := by
  obtain ⟨c', h'⟩ := exists_chart_pt x' z'
  obtain ⟨u, hu⟩ := exists_unit (w := w) z z' hz c c' h h' n
  have e₀ : valT (T := K) z'.left (x'.P.L.U c') (σ.f c') = 0 :=
    not_not.1 fun e => h0 ((mem_nonzeroLocus_iff σ z'.left c' h' q).2 e)
  have e₁ : valT (T := K) z'.left (x'.P.L.U c') (σ.f c') =
      (1 - t) * valT (T := K) z'.left (x'.P.L.U c') (s₀.f c') + t * valT (T := K) z'.left (x'.P.L.U c') (s₁.f c') := by
    have v := EtBaseChange.valT_eq (T := K) z'.left _ h'
    refine (congrArg (valT (T := K) z'.left (x'.P.L.U c')) (hσ c')).trans ((v _).trans ((map_add _ _ _).trans ?_))
    refine congrArg₂ (· + ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (v _).symm))
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (v _).symm))
    · exact (v _).symm.trans (KoszulCx.valH_cst x' z' _ h' _)
    · exact (v _).symm.trans (KoszulCx.valH_cst x' z' _ h' _)
  have e₂ := valT_coords hT z' c' h'
  have e₃ : ∑ j, T j * f (valT (T := k) z.left (x.P.L.U c) ((b j).f c)) =
      u * valT (T := K) z'.left (x'.P.L.U c') (s₁.f c') := by
    rw [e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (congrArg (T j * ·) (hu _ _ (hb j))).trans (mul_left_comm _ _ _)
  rw [e₃, hu _ _ hs]
  linear_combination u * (e₁.symm.trans e₀)
end GlobalTheory.LineFinite
