-- Prove2me | solution 1 for GlobalTheory.ShiftLocConst.shiftB_locConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:06:26.360365+00:00
-- url     : https://prove2.me/submissions/8db3369b-ce10-49cc-ac57-145e96829bf9

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLatticeInvariantSchwartzGlobal
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzBruhatLattice
import Theorems.hex_bd.hex_76.Thm_GlobalTheory_ShiftLocConst_exists_open_of_isotropic
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_28.hex_88.Thm_GlobalTheory_SchrSB_continuous_psiAt
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c5.hex_e4.Thm_GlobalTheory_ThK_locOp_rho
import Theorems.hex_fb.hex_dd.Thm_GlobalTheory_VacResNonvan_symp_vecMulVec_self_eq_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
open scoped GlobalTheory.VacAny
open Topology
noncomputable section
open GlobalTheory GlobalTheory.ShiftLocConst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ShiftLocConst
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a b : ℕ}
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁), ∃ Λ : AddSubgroup (Fv F B.v₁ ⊗[F] E), IsOpen (Λ : Set (Fv F B.v₁ ⊗[F] E)) ∧
      ∀ l l' : (AE F E)ˣ, compFin F E B.v₁ l'.1 - compFin F E B.v₁ l.1 ∈ Λ →
        locOp B.v₁ (G.M'.co.rho B.ψ (partFin B.v₁ (shiftB σ H H' l'))) φ = locOp B.v₁ (G.M'.co.rho B.ψ (partFin B.v₁ (shiftB σ H H' l))) φ := by
  intro F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' hT φ hφ
  have hψ : Continuous B.ψ := hT.base.std.1
  let g : AE F E →ₗ[AF F] Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (AE F E) :=
    { toFun := fun z => cA σ z • Matrix.vecMulVec (incV F H.y) (incV F H'.x)
      map_add' := fun x y => by rw [map_add, add_smul]
      map_smul' := fun c x => by rw [map_smul, smul_assoc, RingHom.id_apply] }
  have hg : ∀ z, g z = Matrix.vecMulVec (incV F H.y) (cA σ z • incV F H'.x) := fun z =>
    (Matrix.vecMulVec_smul _ _ _).symm
  obtain ⟨Λ, hΛ, h⟩ := exists_open_of_isotropic G.M'.co B.v₁ g
    (fun x y => by
      rw [hg, hg]
      exact GlobalTheory.VacResNonvan.symp_vecMulVec_self_eq_zero F E σ _ _ _ H.y hC.hH.yy _ _)
    (GlobalTheory.SchrSB.continuous_psiAt B.ψ hψ B.v₁) hφ
  refine ⟨Λ, hΛ, fun l l' hl => ?_⟩
  rw [(locOp_rho G.M'.co hψ B.v₁ _ hφ).2, (locOp_rho G.M'.co hψ B.v₁ _ hφ).2]
  exact h l.1 l'.1 hl
end GlobalTheory.ShiftLocConst
