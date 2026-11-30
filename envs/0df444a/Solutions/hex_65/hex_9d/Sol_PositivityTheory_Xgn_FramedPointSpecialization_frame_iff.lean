-- Prove2me | solution 1 for PositivityTheory.Xgn.FramedPointSpecialization.frame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:32:01.144789+00:00
-- url     : https://prove2.me/submissions/41ca03b0-2057-48d7-a64b-94fec543847e

import Mathlib
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_36.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtension
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasis
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_unique
import Theorems.hex_36.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LieEigFrame_isEigFrame_pt_iff
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FramedPointSpecialization
namespace PositivityTheory.Xgn.FramedPointSpecialization
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {F : Type} [Field F] {x : Sp F ⟶ S}
    {V : Type} [AddCommGroup V] [Module F V] (M : LieModel G x V) {P : Type} [CommRing P] (act : OAct P G)
    (ρ : P →+* Module.End F V) (σ : P →+* F) (h : M.IsActOf act.act ρ) {n : ℕ} (u : Fin n → V) :
    IsEigFrame act x σ (fun i => M.pt (u i)) ↔
      LinearIndependent F u ∧ Submodule.span F (Set.range u) = eigSp ρ σ := by
  rw [GlobalTheory.CompanionTheory.Ar.Flat.LieEigFrame.isEigFrame_pt_iff S F G x V M P act ρ σ n u h]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Fintype.linearIndependent_iff.2 fun g hg i => ?_, le_antisymm (Submodule.span_le.2 ?_) fun e he => ?_⟩
    · have := (h2 0 (Submodule.zero_mem _)).unique hg.symm (y₂ := 0) (by simp)
      exact congrFun this i
    · rintro _ ⟨i, rfl⟩
      exact h1 i
    · obtain ⟨cf, rfl, -⟩ := h2 e he
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => h2 ▸ Submodule.subset_span ⟨i, rfl⟩, fun e he => ?_⟩
    rw [← h2, Submodule.mem_span_range_iff_exists_fun] at he
    obtain ⟨cf, hcf⟩ := he
    refine ⟨cf, hcf.symm, fun cf' h' => ?_⟩
    exact funext (Fintype.linearIndependent_iffₛ.1 h1 _ _ (h'.symm.trans hcf.symm))
end PositivityTheory.Xgn.FramedPointSpecialization
