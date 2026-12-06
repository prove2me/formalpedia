-- Prove2me | solution 1 for GlobalTheory.VanishNonEll.orbK_eq_zero_of_not_regIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:04:56.126268+00:00
-- url     : https://prove2.me/submissions/00351999-430c-42f8-b295-de81c6b056c4

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCharpolyNotSeparable
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Theorems.hex_20.hex_75.Thm_GlobalTheory_VanishNonEll_natDegree_minpoly_le
import Theorems.hex_d3.hex_5e.Thm_GlobalTheory_VanishNonEll_not_irreducible_map
import Theorems.hex_28.hex_73.Thm_GlobalTheory_VanishNonEll_orbK_eq_zero_of_split
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_91.hex_38.Thm_GlobalTheory_LKCount_orbK_eq_zero_of_cusp
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5a.hex_88.Thm_GlobalTheory_charpoly_algHom_eq_map_minpoly
import Theorems.hex_05.hex_38.Thm_GlobalTheory_orbK_eq_zero_of_charpoly_not_separable
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_SES_swap
import Theorems.hex_cd.hex_52.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_natDegree_minpoly_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishNonEll
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
namespace GlobalTheory.VanishNonEll
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (k₀ : Type) [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀] [IsNonarchimedeanLocalField k₀] [MeasurableSpace k₀] [BorelSpace k₀] [Algebra G.F k₀] (ι₀ : G.C →ₐ[G.F] Matrix (Fin G.n) (Fin G.n) k₀) (k₁ : Type) [Field k₁] [Algebra G.F k₁] (ι₁ : G.C →ₐ[G.F] Matrix (Fin G.n) (Fin G.n) k₁) (H' : Type) [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [T2Space H'] (e : G.GAf × Gr G 1 ≃* GL (Fin G.n) k₀ × H') (π₁ : G.GAf × Gr G 1 →* GL (Fin G.n) k₁),
  (∀ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t) (y : GlobalTheory.LKCx.grp G B.β), (((e (B.embAt x t hx y)).1 : GL (Fin G.n) k₀) : Matrix (Fin G.n) (Fin G.n) k₀).charpoly = (ι₀ ((y.1.1 : G.Cˣ) : G.C)).charpoly ∧ ((π₁ (B.embAt x t hx y) : GL (Fin G.n) k₁) : Matrix (Fin G.n) (Fin G.n) k₁).charpoly = (ι₁ ((y.1.1 : G.Cˣ) : G.C)).charpoly) →
  ∀ (L : G.Level) (K' : Subgroup (Gr G 1)) (K₀ : Subgroup (GL (Fin G.n) k₀)) (K'' : Subgroup H'), IsOpen (K₀ : Set (GL (Fin G.n) k₀)) → IsCompact (K₀ : Set (GL (Fin G.n) k₀)) → IsOpen (K'' : Set H') → IsCompact (K'' : Set H') →
  (L.K.toSubgroup.prod K').map e.toMonoidHom = K₀.prod K'' →
  ∀ (f₀ : GL (Fin G.n) k₀ → ℂ) (f'' : H' → ℂ) (f : G.GAf → ℂ) (f' : Gr G 1 → ℂ),
  (∀ h : G.GAf × Gr G 1, f h.1 * f' h.2 = f₀ (e h).1 * f'' (e h).2) →
  (∀ h : G.GAf × Gr G 1, f h.1 * f' h.2 ≠ 0 → ((π₁ h : GL (Fin G.n) k₁) : Matrix (Fin G.n) (Fin G.n) k₁).charpoly.Separable) →
  IsLocallyConstant f₀ → HasCompactSupport f₀ → (∀ (a b : ℕ) (ε : Fin G.n ≃ Fin a ⊕ Fin b), 0 < a → 0 < b → ∀ (μ : Measure (Fin a → Fin b → k₀)), μ.IsAddHaarMeasure →
    ∀ u : (Fin a → Fin b → k₀) → GL (Fin G.n) k₀,
      (∀ X, (u X : Matrix (Fin G.n) (Fin G.n) k₀) = Matrix.reindex ε.symm ε.symm (Matrix.fromBlocks 1 (Matrix.of X) 0 1)) →
      ∀ g h : GL (Fin G.n) k₀, ∫ X, f₀ (g * (h⁻¹ * u X * h)) ∂μ = 0) →
  (∀ k ∈ K₀, ∀ k' ∈ K₀, ∀ g, f₀ (k * g * k') = f₀ g) → (∀ k ∈ K'', ∀ z, f'' (k⁻¹ * z * k) = f'' z) →
  (∀ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t) (y : GlobalTheory.LKCx.grp G B.β), (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).natDegree = G.n → (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).Separable → ∀ s ∈ GlobalTheory.BCT.twCent (MonoidHom.id H') (e (B.embAt x t hx y)).2, GlobalTheory.LKCount.vol (GlobalTheory.BCT.twCent (MonoidHom.id H') (e (B.embAt x t hx y)).2 ⊓ K'') ((GlobalTheory.BCT.twCent (MonoidHom.id H') (e (B.embAt x t hx y)).2 ⊓ K'').map (MulAut.conj s).toMonoidHom) = 1) →
  ∀ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t) (y : GlobalTheory.LKCx.grp G B.β), ¬ RegIrr G ((y.1.1 : G.Cˣ) : G.C) →
    GlobalTheory.LKCount.orbK (MonoidHom.id _) (L.K.toSubgroup.prod K') (B.embAt x t hx y) (fun h => f h.1 * f' h.2) = 0 := by
  intro p _ G k₀ _ _ _ _ _ _ _ ι₀ k₁ _ _ ι₁ H' _ _ _ _ e π₁ hc L K' K₀ K'' h0o h0c h1o h1c hmap f₀ f'' f f' hprod hsep
    hlc hcs hcusp hbi hf'' hvol B x t hx y hy
  obtain ⟨hc0, hc1⟩ := hc B x t hx y
  by_cases hs1 : ((π₁ (B.embAt x t hx y) : GL (Fin G.n) k₁) : Matrix (Fin G.n) (Fin G.n) k₁).charpoly.Separable
  swap
  · exact GlobalTheory.orbK_eq_zero_of_charpoly_not_separable _ k₁ G.n π₁ _ _ _ hsep hs1
  rw [hc1] at hs1
  have hns := GlobalTheory.SepCharpoly.not_separable_charpoly G.F k₁ G.C G.n ι₁ ((y.1.1 : G.Cˣ) : G.C)
  have hle := natDegree_minpoly_le G.F k₁ G.C G.n G.n_pos ι₁ ((y.1.1 : G.Cˣ) : G.C)
  have hdeg : (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).natDegree = G.n := by
    by_contra h
    exact hns (Or.inl (lt_of_le_of_ne hle h)) hs1
  have hsm : (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).Separable := by
    by_contra h
    exact hns (Or.inr ⟨hdeg, h⟩) hs1
  have hirr : ¬ Irreducible (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)) := fun h => hy ⟨hdeg, hsm, h⟩
  rw [GlobalTheory.charpoly_algHom_eq_map_minpoly G.F k₀ G.C G.n G.rankC ι₀ _ hdeg] at hc0
  have hs0 : (((e (B.embAt x t hx y)).1 : GL (Fin G.n) k₀) : Matrix (Fin G.n) (Fin G.n) k₀).charpoly.Separable := by
    rw [hc0]; exact hsm.map
  have hi0 : ¬ Irreducible
      (((e (B.embAt x t hx y)).1 : GL (Fin G.n) k₀) : Matrix (Fin G.n) (Fin G.n) k₀).charpoly := by
    rw [hc0]
    exact not_irreducible_map _ _ (minpoly.monic (IsIntegral.of_finite G.F _)) hirr
  haveI : Nonempty (Fin G.n) := ⟨⟨0, G.n_pos⟩⟩
  have h0 := GlobalTheory.LKCount.orbK_eq_zero_of_cusp k₀ (Fin G.n) f₀ hlc hcs hcusp _ hs0 hi0 K₀ h0o h0c hbi
  exact orbK_eq_zero_of_split k₀ G.n H' e _ K₀ K'' h0o h0c h1o h1c hmap f₀ f'' _ hprod hbi hf'' _ hs0
    (hvol B x t hx y hdeg hsm) h0
end GlobalTheory.VanishNonEll
