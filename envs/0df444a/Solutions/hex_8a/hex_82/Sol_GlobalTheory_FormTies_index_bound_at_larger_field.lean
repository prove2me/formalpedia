-- Prove2me | solution 1 for GlobalTheory.FormTies.index_bound_at_larger_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:02:30.792698+00:00
-- url     : https://prove2.me/submissions/4547fb03-a2f1-4383-8b29-01cce0e5790f

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Definitions.hex_ba.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IndexBoundAtLargerField
import Theorems.hex_83.hex_d7.Thm_GlobalTheory_FormTies_ringOfIntegersAlgebra_eq
import Theorems.hex_6f.hex_f5.Thm_GlobalTheory_FormTies_coordMap_linearIndependent
import Theorems.hex_9b.hex_85.Thm_GlobalTheory_FormTies_coordMap_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_b0.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l1
import Theorems.hex_66.hex_80.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l1b
import Theorems.hex_22.hex_81.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l1c
import Theorems.hex_c7.hex_8c.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l2
import Theorems.hex_5a.hex_6a.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l4
import Theorems.hex_9d.hex_fc.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l5
import Theorems.hex_4d.hex_ed.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_ram_eq
import Theorems.hex_88.hex_ea.Thm_PI_PrimeLogOverPWork_l5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies
open scoped TensorProduct
open GlobalTheory GlobalTheory.FormTies
namespace GlobalTheory.FormTies
theorem _root_.solution : ∀ (D : D7) (B : WeightFamilies.Prov D) (P6 : ModuliIntegralCharts.Prov D) (j : ℕ) (X : WeightAlgebra.PJ D B P6 j) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (β : ℝ), 0 < p → WeightAlgebra.IsF' ka wL wF T wF.n → ka.n = wF.n + T * wL.n → WeightFamilies.dimY D j ≤ T → Submodule.IsLattice B.KO (B.Mlat j ka) → ReciprocityTheory.ChartRestriction.G.PullbackSections.SpanAt X ka → WeightAlgebra.H2 X (scalOfP B hinj EX p ka wL wF T) ka wL wF → WeightAlgebra.Concl X (scalOfP B hinj EX p ka wL wF T) ka wL wF T nus β → ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [Algebra B.KO K] [Algebra (𝓞 B.KO) (𝓞 K)] [Algebra.IsIntegral (𝓞 B.KO) (𝓞 K)], (∀ x : 𝓞 B.KO, ((algebraMap (𝓞 B.KO) (𝓞 K) x : 𝓞 K) : K) = algebraMap B.KO K (x : B.KO)) → ∃ r : HeightOneSpectrum (𝓞 K) → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ S' : Finset (HeightOneSpectrum (𝓞 K)), ∑ v ∈ S', Formalism.DivisionValues.lw v * r v ≤ β) ∧ ∀ (Bs : DefBase K) (Df : DefSide Bs) (S : IndefData Df) (P : Type) [Group P] [Finite P] (oc : OnConst) (O : OnObj S P oc) (v : HeightOneSpectrum (𝓞 K)) (i : Bs.J) (z : (Fin (O.nZ i) → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j ka) (act : P → B.Cusp j ka → B.Cusp j ka), FormTie X hinj EX p ka wL wF T O v i z act → ∀ e : ℕ, (T : ℝ) * nus (placeBelow (K := B.KO) v) ≤ e → ∀ W : Submodule K (Fin (O.nZ i) → K), (lix v (cut W (O.Ms i)) (cut W (O.Th v i)) : ℝ) ≤ ((ramOver (K := B.KO) v * e : ℕ) : ℝ) * (Module.finrank K W : ℝ) + r v := by
  intro D B P6 j X hinj EX p ka wL wF T nus β _ _ _ _ hM _ _ hC K _ _ _ _ A hint hA
  obtain rfl := ringOfIntegersAlgebra_eq A hA
  let Q : Formalism.MainNotions.Gaps.LocalGlobalPassage.Run D B P6 := ⟨j, X, scalOfP B hinj EX p ka wL wF T, ka, wL, wF, T, nus, β⟩
  obtain ⟨r, h0, h1, h2, h3⟩ := Formalism.MainNotions.Gaps.LocalGlobalPassage.l2 Q (fun la => Formalism.MainNotions.Gaps.LocalGlobalPassage.l1 la)
    (fun la => Formalism.MainNotions.Gaps.LocalGlobalPassage.l1b la) (fun la => Formalism.MainNotions.Gaps.LocalGlobalPassage.l1c la) hM hC
  refine ⟨fun v => (v.asIdeal.ramificationIdx (𝓞 B.KO) : ℝ) * r (v.under (𝓞 B.KO)),
    fun v => mul_nonneg (Nat.cast_nonneg _) (h0 _), fun S' => (Formalism.MainNotions.Gaps.LocalGlobalPassage.l4 r h0 h1 S').trans h2, ?_⟩
  intro Bs Df S P _ _ oc O v i z act ht e he W
  have hpl : placeBelow (K := B.KO) v = v.under (𝓞 B.KO) := rfl
  have hram : ramOver (K := B.KO) v = v.asIdeal.ramificationIdx (𝓞 B.KO) := Formalism.MainNotions.Gaps.LocalGlobalPassage.ram_eq v
  obtain ⟨h4, h5⟩ := h3 (v.under (𝓞 B.KO))
  have hMs : O.Ms i = Formalism.MainNotions.Gaps.LocalGlobalPassage.up (coordMap z) Q.M0 := ht.Ms_eq
  have hTh : Formalism.MainNotions.Gaps.LocalGlobalPassage.up (coordMap z) (Q.M0 ⊓ Q.Th0) ≤ O.Th v i := by
    rw [ht.Th_eq]
    exact Submodule.span_mono (Set.image_mono fun f hf => hf.2)
  rw [hMs]
  exact Formalism.MainNotions.Gaps.LocalGlobalPassage.l5 (coordMap z) (coordMap_linearIndependent z) (coordMap_span z) Q.M0 (Q.M0 ⊓ Q.Th0) hM.fg
    hM.span_eq_top h4 inf_le_left v e (r (v.under (𝓞 B.KO))) (ramOver (K := B.KO) v * e)
    (by rw [hram]; push_cast; rfl) (h5 e (by rw [Int.cast_natCast, ← hpl]; exact he)) (O.Th v i) hTh W
end GlobalTheory.FormTies
