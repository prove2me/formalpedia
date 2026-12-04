-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.SameOff.mulVec_mem_latS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:55:39.879388+00:00
-- url     : https://prove2.me/submissions/2fbe353c-4c33-430b-8e16-87bd561ecca3

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_00.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulEqInteger
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicConjugateCharacterStandardForms
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_dd.hex_cd.Thm_GlobalTheory_LatticeStabLocal_IsComb_smul
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_ThetaConj_CjF_add
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.SameOff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.SameOff
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (S : Subring (E ⊗[F] R)) (g : Matrix (Fin n) (Fin n) E)
    {L M : Submodule (𝓞 E) (Fin n → E)} (h : ∀ x ∈ L, g *ᵥ x ∈ M) {X : Fin n → E ⊗[F] R}
    (hX : X ∈ Formalism.UG.latS (F := F) R S L) :
    g.map (Formalism.UG.inclE (F := F) R) *ᵥ X ∈ Formalism.UG.latS (F := F) R S M := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact Submodule.subset_span ⟨_, h x hx, funext fun i => RingHom.map_mulVec _ g x i⟩
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subring.smul_def, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ a hx
end GlobalTheory.Mem.Col2.SameOff
