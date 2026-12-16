-- Prove2me | solution 1 for GlobalTheory.LowKInto.lowPart_map_into
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:49:17.160188+00:00
-- url     : https://prove2.me/submissions/3834999c-2ff2-4536-b54f-3efc0eb7517f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_87.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialTripleProductStatement
import Definitions.hex_9e.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedKStableFiniteExtensionStatement
import Definitions.hex_94.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLowPartKEquivariantStatement
import Definitions.hex_61.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartPreservedByEquivariant
import Theorems.hex_31.hex_82.Thm_GlobalTheory_LowKInto_isCompl_of_disjoint
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IndLine_fockDeg_le_pol
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_c1.hex_c0.Thm_GlobalTheory_T_lowPart_finite_dimensional
import Theorems.hex_cc.hex_6b.Thm_GlobalTheory_T_low_part_compact_stable
import Theorems.hex_01.hex_12.Thm_GlobalTheory_T_matched_K_stable_finite_extension
import Theorems.hex_0c.hex_a7.Thm_GlobalTheory_T_matched_low_part_K_equivariant
import Theorems.hex_ca.hex_31.Thm_GlobalTheory_T_matched_polynomial_triple_product
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_T_real_line_polynomial_equivariance
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LowKInto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LowKInto
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ T : R.Pi →ₗ[ℂ] R.Pi, KEqOn B G.M om R.p (lowPartInf B G.M R.p) T →
        ∀ x ∈ lowPartInf B G.M R.p, T x ∈ lowPartInf B G.M R.p := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM T hT
  set V := lowPartInf B G.M R.p with hVdef
  haveI hfin : FiniteDimensional ℂ V := GlobalTheory.T.lowPart_finite_dimensional hKP F E σ B a a' G X om om' R Rf hM
  have hstab := (GlobalTheory.T.low_part_compact_stable hKP F E σ B a a' G X om om' R Rf hM).1
  have hact := (GlobalTheory.T.real_line_polynomial_equivariance hKP F E σ B a a' G X om om' hM.triple).2.2.2
  haveI : FiniteDimensional ℂ (V.map T) := Module.Finite.map V T
  obtain ⟨N, hNst, hVN, hU⟩ := GlobalTheory.T.matched_K_stable_finite_extension hKP F E σ B a a' G X om om' R Rf hM (V.map T) inferInstance
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (V ⊔ N)
  have hc := isCompl_of_disjoint V N C hVN hC
  let π : R.Pi →ₗ[ℂ] R.Pi := N.subtype ∘ₗ Submodule.linearProjOfIsCompl N (V ⊔ C) hc
  have hπ : ∀ y ∈ V, ∀ n ∈ N, π (y + n) = n := by
    intro y hy n hn
    have h1 : Submodule.linearProjOfIsCompl N (V ⊔ C) hc y = 0 :=
      (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hc).2 (Submodule.mem_sup_left hy)
    have h2 : Submodule.linearProjOfIsCompl N (V ⊔ C) hc n = ⟨n, hn⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hc ⟨n, hn⟩
    show N.subtype (Submodule.linearProjOfIsCompl N (V ⊔ C) hc (y + n)) = n
    rw [map_add, h1, h2, zero_add]
    rfl
  have hTV : ∀ x ∈ V, T x ∈ V ⊔ N := fun x hx => hU (Submodule.mem_map_of_mem hx)
  let S : R.Pi →ₗ[ℂ] R.Pi := π ∘ₗ T
  have hSN : ∀ x ∈ V, S x ∈ N := fun x _ => (Submodule.linearProjOfIsCompl N (V ⊔ C) hc (T x)).2
  have hS : KEqOn B G.M om R.p V S := by
    intro k hk f hf f₁ hf₁ hfV g hg g₁ hg₁ hSf
    obtain ⟨v, hv, n, hn, hvn⟩ := Submodule.mem_sup.1 (hTV _ hfV)
    have hng : n = R.p g := by
      rw [← hSf]
      show n = π (T (R.p f))
      rw [← hvn, hπ v hv n hn]
    obtain ⟨fv, hfvD, rfl⟩ := (Submodule.mem_map).1 hv
    have hfvP : fv ∈ G.M.Pol B.ψ B.emb := fockDeg_le_pol G.M B.ψ B.emb _ hfvD
    have hTtop : T (R.p f) ∈ (G.M.Pol B.ψ B.emb).map R.p := by
      rw [hM.real.quot.onto]; exact Submodule.mem_top
    obtain ⟨t, ht, hpt⟩ := (Submodule.mem_map).1 hTtop
    obtain ⟨t₁, -, ht₁, -⟩ := hact k hk t ht
    obtain ⟨fv₁, -, hfv₁, -⟩ := hact k hk fv hfvP
    have hTf₁ : T (R.p f₁) = R.p t₁ := hT k hk f hf f₁ hf₁ hfV t ht t₁ ht₁ hpt.symm
    have hsum : R.p t = R.p fv + R.p g := by rw [hpt, ← hvn, hng]
    have hsum₁ := GlobalTheory.T.matched_polynomial_triple_product hKP F E σ B a a' G X om om' R Rf hM k hk t ht fv hfvP g hg t₁ fv₁ g₁ ht₁ hfv₁ hg₁ hsum
    have hv₁ : R.p fv₁ ∈ V := hstab k hk fv hfvP fv₁ hfv₁ ⟨fv, hfvD, rfl⟩
    have hg₁N : R.p g₁ ∈ N := hNst k hk g hg g₁ hg₁ (hng ▸ hn)
    show π (T (R.p f₁)) = R.p g₁
    rw [hTf₁, hsum₁, hπ _ hv₁ _ hg₁N]
  intro x hx
  have h0 := GlobalTheory.T.matched_low_part_K_equivariant hKP F E σ B a a' G X om om' R Rf hM S hS N hNst hVN hSN x hx
  obtain ⟨v, hv, n, hn, hvn⟩ := Submodule.mem_sup.1 (hTV x hx)
  have : n = 0 := by
    have e : S x = π (T x) := rfl
    rw [e, ← hvn, hπ v hv n hn] at h0
    exact h0
  rw [← hvn, this, add_zero]
  exact hv
end GlobalTheory.LowKInto
