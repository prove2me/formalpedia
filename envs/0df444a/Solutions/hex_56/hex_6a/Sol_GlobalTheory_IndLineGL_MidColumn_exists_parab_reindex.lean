-- Prove2me | solution 1 for GlobalTheory.IndLineGL.MidColumn.exists_parab_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:18.358285+00:00
-- url     : https://prove2.me/submissions/718014b5-2c8a-4ced-a95b-28e44a786093

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {α : Type} [Fintype α] [LinearOrder α] {m m' : α → Type} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [∀ a, Fintype (m' a)] [∀ a, DecidableEq (m' a)] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']
namespace GlobalTheory.IndLineGL.MidColumn
theorem _root_.solution {e : (Σ a, m a) ≃ n} {e' : (Σ a, m' a) ≃ n'} (τ : ∀ a, m' a ≃ m a) (ψ : n' ≃ n)
    (h : ∀ a i, ψ (e' ⟨a, i⟩) = e ⟨a, τ a i⟩) (p : parab k e') :
    ∃ q : parab k e, (q : GL n k) = Units.map (Matrix.reindexAlgEquiv k k ψ).toMonoidHom (p : GL n' k) ∧
      leviProj k e q = leviMap k τ (leviProj k e' p) := by
  have hs : ∀ a x, ψ.symm (e ⟨a, x⟩) = e' ⟨a, (τ a).symm x⟩ := fun a x => by
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  refine ⟨⟨Units.map (Matrix.reindexAlgEquiv k k ψ).toMonoidHom (p : GL n' k), mem_parab_iff.2 fun a b i j hab => ?_⟩,
    rfl, ?_⟩
  · show Matrix.reindex ψ ψ ((p : GL n' k) : Matrix n' n' k) (e ⟨a, i⟩) (e ⟨b, j⟩) = 0
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs, hs]
    exact mem_parab_iff.1 p.2 a b _ _ hab
  · funext a
    ext i j
    show Matrix.reindex ψ ψ ((p : GL n' k) : Matrix n' n' k) (e ⟨a, i⟩) (e ⟨a, j⟩) =
      Matrix.reindex (τ a) (τ a) ((leviProj k e' p a : GL (m' a) k) : Matrix (m' a) (m' a) k) i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs, hs, Matrix.reindex_apply, Matrix.submatrix_apply,
      leviProj_apply]
end GlobalTheory.IndLineGL.MidColumn
