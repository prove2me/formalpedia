-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.Dil.lat_eq_of_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T05:44:28.268667+00:00
-- url     : https://prove2.me/submissions/73b2a9ed-f28e-4050-afc7-6a0f911f7c25

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_64.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinatesStatement
import Definitions.hex_90.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlaceStatement
import Definitions.hex_c8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevelsStatement
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrime
import Theorems.hex_0b.hex_3e.Thm_GlobalTheory_Mem_Col2_HAt_Dil_dia_mul_stab
import Theorems.hex_3c.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_Comp_eq_glob_of_hat
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_63.hex_17.Thm_Formalism_UG_P_global_lattice_equiv_holds
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_c1.hex_63.Thm_GlobalTheory_OrthoCoord_span_eq_top
import Theorems.hex_e7.hex_b2.Thm_GlobalTheory_ThetaTranslSpan_span_eq_top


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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
namespace GlobalTheory.Mem.Col2.HAt.Dil
theorem _root_.solution (S : StepLevel F E σ J T f bad) (L L' : Submodule (𝓞 E) (Fin n → E))
    (hL : Submodule.IsLattice E L) (hL' : Submodule.IsLattice E L')
    (y y' δ : UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hy : ∀ x : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F,
      x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) L ↔
      ((y.1)⁻¹).1 *ᵥ x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) S.Lb)
    (hy' : ∀ x : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F,
      x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) L' ↔
      ((y'.1)⁻¹).1 *ᵥ x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) S.Lb)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (T : 𝓞 F) ∈ v.asIdeal) (k : ℤ) (hδ : IsDia S v hv k δ)
    (γ : GL (Fin n) E) (κ : S.U)
    (he : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y'.1 = y.1 * δ.1 * κ.1) :
    Formalism.L2.Forms.mulLat γ.1 L' = L := by
  have e1 : L = Formalism.UG.CS.globLat y.1 S.Lb :=
    Formalism.L2.GlobalTheoryTheory.Comp.eq_glob_of_hat ⟨Module.Finite.iff_fg.2 hL.fg, hL.span_eq_top⟩ _ hy
  have e2 : L' = Formalism.UG.CS.globLat y'.1 S.Lb :=
    Formalism.L2.GlobalTheoryTheory.Comp.eq_glob_of_hat ⟨Module.Finite.iff_fg.2 hL'.fg, hL'.span_eq_top⟩ _ hy'
  have e3 := Formalism.UG.P.global_lattice_equiv_holds F E (Fin n) S.Lb γ y'.1 (δ.1 * κ.1)⁻¹
    (inv_mem (dia_mul_stab S δ v hv k hδ κ))
  rw [he, mul_assoc y.1, mul_inv_cancel_right, ← e1, ← e2] at e3
  rw [e3]
  rfl
end GlobalTheory.Mem.Col2.HAt.Dil
