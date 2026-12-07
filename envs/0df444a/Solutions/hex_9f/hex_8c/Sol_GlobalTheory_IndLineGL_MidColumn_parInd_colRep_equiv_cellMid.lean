-- Prove2me | solution 1 for GlobalTheory.IndLineGL.MidColumn.parInd_colRep_equiv_cellMid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:50.546624+00:00
-- url     : https://prove2.me/submissions/643d4919-286a-4a25-9a12-6c8bc5522c18

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_05.hex_98.Thm_GlobalTheory_IndLineGL_MidColumn_parInd_transport
import Theorems.hex_5c.hex_85.Thm_GlobalTheory_IndLineGL_MidColumn_colRep_detPair_equiv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_60.hex_52.Thm_GlobalTheory_SmGL_Placing_parInd_jac_placing
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL.MidColumn
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (a a' m : ℕ) (α₀ β₀ : kˣ →* ℂˣ) (b : SizeMatrix (Two (Fin a) (Fin a')) fun j : Fin 3 => Fin (blk3 m j))
    (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Two (Fin a) (Fin a') i) (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin (blk3 m j))
    (hm : b.1 false 1 + b.1 true 1 = m),
    Nonempty (Representation.Equiv ((parInd (g 1) (colRep f (detPair k a a' α₀ β₀) 1)).comp (glCast k hm))
      (cellMid k α₀ β₀ b.1)) := by
  intro k _ _ _ _ a a' m α₀ β₀ b f g hm
  let e' : (Σ x, Two (Fin (b.1 false 1)) (Fin (b.1 true 1)) x) ≃ Fin (b.1 false 1 + b.1 true 1) :=
    (Equiv.sigmaCongrRight (twoBlocks fun i => b.1 i 1)).trans ((g 1).trans (finCongr hm).symm)
  let ρ₂ := (extTensor (detRep (Fin (b.1 false 1)) (α₀ * absPow k ((((b.1 false 0 : ℕ) : ℂ) - (b.1 false 2 : ℕ)) / 2)))
      (detRep (Fin (b.1 true 1)) (β₀ * absPow k ((((b.1 true 0 : ℕ) : ℂ) - (b.1 true 2 : ℕ)) / 2)))).comp
      (leviTwo k (Fin (b.1 false 1)) (Fin (b.1 true 1))).symm.toMonoidHom
  have h₁ : Nonempty (Representation.Equiv
      (parInd e' ((colRep f (detPair k a a' α₀ β₀) 1).comp (leviMap k (twoBlocks fun i => b.1 i 1))))
      ((parInd (g 1) (colRep f (detPair k a a' α₀ β₀) 1)).comp (glCast k hm))) :=
    parInd_transport (k := k) (g 1) e' (twoBlocks fun i => b.1 i 1) (finCongr hm)
      (fun x i => Equiv.apply_symm_apply _ _) (colRep f (detPair k a a' α₀ β₀) 1)
  have h₂ : Nonempty (Representation.Equiv
      ((colRep f (detPair k a a' α₀ β₀) 1).comp (leviMap k (twoBlocks fun i => b.1 i 1))) ρ₂) :=
    colRep_detPair_equiv (k := k) a a' α₀ β₀ b.1 f
  have h₃ : Nonempty (Representation.Equiv (parInd e' ρ₂) (cellMid k α₀ β₀ b.1)) :=
    (Placing.parInd_jac_placing k Bool (Fin (b.1 false 1 + b.1 true 1))
      (Two (Fin (b.1 false 1)) (Fin (b.1 true 1))) e' (two (stdSum rfl)) (ℂ ⊗[ℂ] ℂ)).1 ρ₂
  obtain ⟨φ₁⟩ := h₁
  obtain ⟨φ₂⟩ := h₂
  obtain ⟨φ₃⟩ := h₃
  exact ⟨(φ₁.symm.trans (GlobalTheory.LocGL.parIndEquiv e' φ₂)).trans φ₃⟩
end GlobalTheory.IndLineGL.MidColumn
