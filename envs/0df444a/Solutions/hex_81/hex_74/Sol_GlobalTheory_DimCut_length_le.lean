-- Prove2me | solution 1 for GlobalTheory.DimCut.length_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:46:45.263189+00:00
-- url     : https://prove2.me/submissions/9da4e7fd-0c4a-4dd1-8d6a-6d90cbcf4c0f

import Mathlib
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Theorems.hex_6d.hex_bc.Thm_GlobalTheory_DimCut_le_iff_specializes
import Theorems.hex_aa.hex_18.Thm_GlobalTheory_DimCut_exists_ltSeries_notMem
import Theorems.hex_68.hex_de.Thm_GlobalTheory_DimCut_isClosed_singleton_of_finite
import Theorems.hex_82.hex_f9.Thm_GlobalTheory_DimCut_finite_of_subset_isAffineOpen
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.DimCut
variable {X : Scheme.{0}}
namespace GlobalTheory.DimCut
theorem _root_.solution {K : Type} [Field K] (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] (r : ℕ) :
    ∀ (D : Fin r → X.Opens), (∀ i, IsAffineOpen (D i)) →
      (∀ i (y : X), ∃ (V : X.Opens) (g : Γ(X, V)), y ∈ V ∧ D i ⊓ V = X.basicOpen g) →
      ∀ W : Set X, IsClosed W → {y ∈ W | ∀ i, y ∉ D i}.Finite → ∀ p : LTSeries X, p.last ∈ W → p.length ≤ r := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have nc : ∀ {x y : X}, x < y → ¬ IsClosed ({y} : Set X) := fun hxy hc =>
    hxy.ne ((le_iff_specializes.1 hxy.le).mem_closed hc rfl)
  induction r with
  | zero =>
    intro D _ _ W hW hf p hp
    by_contra h
    exact nc (p.strictMono (show (0 : Fin (p.length + 1)) < Fin.last _ from Fin.pos_iff_ne_zero.2 fun e => h (by have := congrArg Fin.val e; simp at this; omega)))
      (isClosed_singleton_of_finite hW (by simpa using hf) hp)
  | succ r ih =>
    intro D hD hg W hW hf p hp
    by_cases h0 : p.length = 0
    · omega
    have h01 : p.head < (p.tail h0).head := by
      rw [RelSeries.head_tail]
      refine p.strictMono (show (0 : Fin (p.length + 1)) < 1 from ?_)
      have : 1 % (p.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [Fin.lt_def, this]
    obtain ⟨y, hy, hyD⟩ : ∃ y, y < (p.tail h0).head ∧ y ∉ D 0 := by
      obtain ⟨y, hy, hyD⟩ := Set.not_subset.1 fun h => nc h01 (isClosed_singleton_of_finite isClosed_closure
        (finite_of_subset_isAffineOpen f (hD 0) isClosed_closure h) (subset_closure (Set.mem_singleton _)))
      have hy' : y ≤ (p.tail h0).head := le_iff_specializes.2 (specializes_iff_mem_closure.2 hy)
      by_cases h : (p.tail h0).head ≤ y
      · exact ⟨p.head, h01, fun h' => hyD ((le_iff_specializes.1 (h01.le.trans h)).mem_open (D 0).isOpen h')⟩
      · exact ⟨y, lt_of_le_not_ge hy' h, hyD⟩
    let p' : LTSeries X := (p.tail h0).cons y hy
    obtain ⟨V, g, hV, e⟩ := hg 0 y
    obtain ⟨q, h₁, h₂, h₃⟩ := exists_ltSeries_notMem p' (by simp [p']) g e (by simpa [p'] using hV)
      (by simpa [p'] using hyD)
    have hl : p'.last = p.last := by simp [p']
    have hn : p'.length = p.length := by simp [p']; omega
    have := ih (fun i => D i.succ) (fun i => hD _) (fun i => hg _) (W ∩ (D 0 : Set X)ᶜ)
      (hW.inter (D 0).isOpen.isClosed_compl) (hf.subset fun z hz => ⟨hz.1.1, Fin.cases hz.1.2 hz.2⟩) q
      ⟨(le_iff_specializes.1 (hl ▸ h₂)).mem_closed hW hp, h₃⟩
    omega
end GlobalTheory.DimCut
