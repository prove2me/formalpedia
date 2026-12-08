-- Prove2me | solution 1 for GlobalTheory.QPl.Inhab.exists_spherical_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:41:50.768692+00:00
-- url     : https://prove2.me/submissions/110dc4eb-0bef-44b5-aa54-a738d4506108

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsOneComb
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleStep
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHeisenbergCombinationSplitPlaceDatumStatement
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeToPositionOneUniformInLevelStatement
import Definitions.hex_3b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalZetaIntegralOpenSubgroup
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_d4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingAffPtUncurry
import Definitions.hex_e7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstVertexParahoricLevelChainTwist
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_68.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleDescentOfParity
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_QPl_Inhab_exists_isOneComb
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_55.hex_02.Thm_GlobalTheory_GlEmbed_exists_gl
import Theorems.hex_71.hex_b0.Thm_GlobalTheory_LocMod_DblInhab_exists_dbl
import Theorems.hex_6a.hex_96.Thm_GlobalTheory_LocMod_PinModel_exists_dbl
import Theorems.hex_55.hex_58.Thm_GlobalTheory_LocMod_PinModel_exists_isOne
import Theorems.hex_a2.hex_52.Thm_GlobalTheory_LocMod_PinModel_isCombAt_one
import Theorems.hex_16.hex_4f.Thm_GlobalTheory_LocMod_Witness_exists_haar
import Theorems.hex_b3.hex_7c.Thm_GlobalTheory_QPl_Model_covers_ind
import Theorems.hex_51.hex_80.Thm_GlobalTheory_QPl_Model_exists_gl
import Theorems.hex_e6.hex_8d.Thm_GlobalTheory_QPl_Model_exists_haar
import Theorems.hex_81.hex_4d.Thm_GlobalTheory_QPl_Model_hasTypes_ind
import Theorems.hex_82.hex_c1.Thm_GlobalTheory_QPl_Model_isCO_sph
import Theorems.hex_fa.hex_d8.Thm_GlobalTheory_QPl_Model_isOpen_ker
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QPl_Model_xi_ind
import Theorems.hex_d8.hex_35.Thm_GlobalTheory_SplitWeil_Model_exists_isUnitVol
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_SplitWeil_exists_isUnitVol
import Theorems.hex_4e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_exists_gl
import Theorems.hex_dc.hex_a0.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_isOpen_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open GlobalTheory.Unf.Inhab GlobalTheory.QPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.Inhab
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.QPl.Inhab
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (S : Dbl2 ψ σ) {k : Type} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] (q : GlobalTheory.FinPl.SplitPt D k) {ψk : AddChar k Circle}
    (hk : (ofSplit q).IsChar ψ ψk) (hc : HasConductor ψk 1) {μ₁ μ₂ : kˣ →* ℂˣ} (c₁ : (ofSplit q).IsComp S.χ₁⁻¹ μ₁)
    (c₂ : (ofSplit q).IsComp S.χ₂⁻¹ μ₂) (u₁ : IsUnram μ₁) (u₂ : IsUnram μ₂) : ∃ Q : QStep S, Q.q.v = q.v ∧ IsSpherical Q := by
  borelize k
  obtain ⟨ν, hν⟩ := GlobalTheory.SplitWeil.exists_isUnitVol (k := k)
  haveI := hν.1
  obtain ⟨F, -⟩ := DblInhab.exists_dbl D k (ofSplit q) σ S.B S.J S.B' _ _ _ (Frame.ofGL 1) (Frame.ofGL 1) (Frame.ofGL 1) 1 one_ne_zero
  obtain ⟨gl₀, l₀⟩ := Model.exists_gl q _ F.G₀
  obtain ⟨gl₁, l₁⟩ := Model.exists_gl q _ F.G₁
  obtain ⟨gl₂, l₂⟩ := Model.exists_gl q _ F.G₂
  obtain ⟨Φ₁, h₁, -⟩ := PinModel.exists_isOne (k := k) (Y := Fin S.J.W₀.rank ⊕ Fin (2 * σ + 1 + 1))
    (Y' := Fin S.B.A.rank ⊕ Fin (2 * σ + 1 + 1 + 1))
  obtain ⟨Φ₂, h₂, -⟩ := PinModel.exists_isOne (k := k) (Y := Fin S.B'.A.rank ⊕ Fin (2 * σ + 1))
    (Y' := Fin S.J.W₀.rank ⊕ Fin (2 * σ + 1 + 1))
  have e₁ : Φ₁.1 = Model.ind k _ _ := h₁
  have e₂ : Φ₂.1 = Model.ind k _ _ := h₂
  obtain ⟨m₁, a₁, b₁⟩ := Model.exists_haar ν (Fin S.J.W₀.rank)
  obtain ⟨m₂, a₂, b₂⟩ := Model.exists_haar ν (Fin S.B'.A.rank)
  obtain ⟨x₀, one₀⟩ := exists_isOneComb (P := σ + 1 + 1) hc hν (by omega) (by omega)
    (Model.sph k (Fin S.B.A.rank ⊕ Fin (2 * σ + 1 + 1 + 1))) Model.isCO_sph.1 1
  choose x₂ one₂ using fun β => exists_isOneComb (P := σ + 1) hc hν (by omega) (by omega)
    (Model.sph k (Fin S.B'.A.rank ⊕ Fin (2 * σ + 1))) Model.isCO_sph.1 β
  exact ⟨{ k := k, ν := ν, unitVol := hν, q := q, ψk := ψk, char := hk, cond := hc, c := 2 * σ, F := F
           n₀ := Fin S.B.A.rank, n₁ := Fin S.J.W₀.rank, n₂ := Fin S.B'.A.rank
           gl₀ := gl₀, gl₁ := gl₁, gl₂ := gl₂, loc₀ := l₀, loc₁ := l₁, loc₂ := l₂, μ₁ := μ₁, μ₂ := μ₂, comp₁ := c₁, comp₂ := c₂
           open₁ := Model.isOpen_ker u₁, open₂ := Model.isOpen_ker u₂, L₀ := Model.sph k _, L₁ := Model.sph k _
           L₂ := Model.sph k _, co₁ := Model.isCO_sph, co₂ := Model.isCO_sph
           le₁ := le_rfl, le₂ := le_rfl, Φ₁ := Φ₁, Φ₂ := Φ₂
           ty₁ := e₁ ▸ Model.hasTypes_ind u₁, ty₂ := e₂ ▸ Model.hasTypes_ind u₂
           D₁ := Finsupp.single 0 1, D₂ := Finsupp.single 0 1
           dat₁ := e₁ ▸ PinModel.isCombAt_one _ ψ _ _, dat₂ := e₂ ▸ PinModel.isCombAt_one _ ψ _ _
           α := 1, A₁ := {1}, A₂ := {1}
           cov₁ := e₁ ▸ Model.covers_ind hc hν μ₁
           cov₂ := fun γ hγ => by rw [Finset.mem_singleton.1 hγ, e₂]; exact Model.covers_ind hc hν μ₂
           d₁ := fun _ => Finsupp.single 0 1, d₂ := fun _ _ => Finsupp.single 0 1
           ent₁ := fun γ => by
             rw [Finset.mem_singleton.1 γ.2, e₁]
             exact (congrArg _ (Model.xi_ind (c := 2 * σ + 1) hc hν μ₁)).mpr (PinModel.isCombAt_one _ ψ F.F₀ F.F₁)
           ent₂ := fun γ β => by
             rw [Finset.mem_singleton.1 γ.2, Finset.mem_singleton.1 β.2, e₂]
             exact (congrArg _ (Model.xi_ind (c := 2 * σ) hc hν μ₂)).mpr (PinModel.isCombAt_one _ ψ F.F₁ F.F₂)
           e₀ := x₀, e₂ := fun β => x₂ β.1, one₀ := one₀, one₂ := fun β => one₂ β.1
           m₁ := m₁, m₂ := m₂, haar₁ := a₁, haar₂ := a₂, vol₁ := b₁, vol₂ := b₂ }, rfl, h₁, h₂, rfl, rfl, rfl, rfl, rfl, rfl⟩
end GlobalTheory.QPl.Inhab
